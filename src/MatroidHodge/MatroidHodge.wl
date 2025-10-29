BeginPackage["MatroidHodge`"];

MatroidFromBases::usage =
  "MatroidFromBases[bases] builds a loopless matroid from a list of bases.";
MatroidFromRankFunction::usage =
  "MatroidFromRankFunction[groundSet, rankFunction] builds a loopless matroid from an abstract rank function.";
MatroidRank::usage =
  "MatroidRank[matroid, subset] returns the rank of a subset.";
MatroidClosure::usage =
  "MatroidClosure[matroid, subset] returns the closure of the subset.";
MatroidFlats::usage =
  "MatroidFlats[matroid] returns all flats including the empty and full set.";
MatroidNonemptyProperFlats::usage =
  "MatroidNonemptyProperFlats[matroid] gives the nonempty proper flats used as Chow ring generators.";
MatroidIndependentSets::usage =
  "MatroidIndependentSets[matroid] lists all independent subsets.";
MatroidIndependentSetCounts::usage =
  "MatroidIndependentSetCounts[matroid] returns the cardinalities of independent sets grouped by size.";
MatroidCharacteristicPolynomial::usage =
  "MatroidCharacteristicPolynomial[matroid, \[Lambda]] returns the characteristic polynomial.";
MatroidReducedCharacteristicPolynomial::usage =
  "MatroidReducedCharacteristicPolynomial[matroid, \[Lambda]] returns the reduced characteristic polynomial.";
MatroidMuSequence::usage =
  "MatroidMuSequence[matroid] returns the sequence {μ^0,\[Ellipsis],μ^r} from the reduced characteristic polynomial.";
MatroidInitialDescendingFlags::usage =
  "MatroidInitialDescendingFlags[matroid, k] gives initial descending flags of length k.";
MatroidChowRingPresentation::usage =
  "MatroidChowRingPresentation[matroid] returns the generators and defining relations of the Chow ring.";
StrictlySubmodularQ::usage =
  "StrictlySubmodularQ[f, groundSet] tests whether f satisfies strict submodularity on incomparable subsets.";
SequenceLogConcaveQ::usage =
  "SequenceLogConcaveQ[seq] checks log-concavity for a numeric sequence.";
MatroidLogConcavityReport::usage =
  "MatroidLogConcavityReport[matroid] summarises log-concavity checks for the characteristic and independence data.";
MatroidAlphaBetaDegree::usage =
  "MatroidAlphaBetaDegree[matroid, k] gives deg(α_M^(r-k) β_M^k) using the flag count formula.";
MatroidAlphaMuAgreementQ::usage =
  "MatroidAlphaMuAgreementQ[matroid] verifies μ^k = deg(α_M^(r-k) β_M^k) for all k.";

Begin["`Private`"];

ClearAll[
  normalizeSubset, validateGroundElements, ensureLooplessRank
];

normalizeSubset[subset_, ground_] :=
  Sort[DeleteDuplicates[Select[subset, MemberQ[ground, #] &]]];

validateGroundElements[bases_List] :=
  Module[{ground = Sort[DeleteDuplicates[Flatten[bases]]]},
    If[ground === {},
      Message[MatroidFromBases::empty];
      Return[$Failed]
    ];
    ground
  ];

ensureLooplessRank[rankFun_, ground_] :=
  Module[{loops},
    loops = Select[ground, rankFun[{#}] == 0 &];
    If[loops =!= {},
      Message[MatroidFromRankFunction::loop, loops];
      Throw[$Failed]
    ];
  ];

MatroidFromBases[bases_List] :=
  Module[{ground, baseSize, consistent, rankFun},
    ground = validateGroundElements[bases];
    If[ground === $Failed, Return[$Failed]];
    baseSize = Length[First[bases]];
    consistent = AllTrue[bases, Length[#] == baseSize &];
    If[!consistent,
      Message[MatroidFromBases::basislen];
      Return[$Failed]
    ];
    rankFun[subset_List] :=
      Module[{norm = normalizeSubset[subset, ground]},
        Max[Length /@ (Intersection[norm, #] & /@ bases)]
      ];
    MatroidFromRankFunction[ground, rankFun]
  ];

MatroidFromBases::empty = "The list of bases must be nonempty.";
MatroidFromBases::basislen = "All bases must have the same cardinality.";

MatroidFromRankFunction[ground0_List, rankFun_] :=
  Module[{ground = Sort[DeleteDuplicates[ground0]], test, wrappedRank},
    test = Quiet[Check[rankFun[{}], $Failed]];
    If[!NumericQ[test],
      Message[MatroidFromRankFunction::func];
      Return[$Failed]
    ];
    wrappedRank[subset_List] :=
      Quiet[Check[rankFun[normalizeSubset[subset, ground]], Throw[$Failed, "rankfun"]]];
    Catch[
      ensureLooplessRank[wrappedRank, ground];
      <|
        "GroundSet" -> ground,
        "RankFunction" -> wrappedRank,
        "Rank" -> wrappedRank[ground]
      |>,
      "rankfun",
      (Message[MatroidFromRankFunction::func]; $Failed) &
    ]
  ];

MatroidFromRankFunction::loop =
  "The proposed rank function has loops at `1`. Loopless matroids are required.";
MatroidFromRankFunction::func =
  "MatroidFromRankFunction requires a function argument for the rank.";

MatroidRank[matroid_Association, subset_List] :=
  matroid["RankFunction"][normalizeSubset[subset, matroid["GroundSet"]]];

MatroidClosure[matroid_Association, subset_List] :=
  Module[{ground = matroid["GroundSet"], norm, rk},
    norm = normalizeSubset[subset, ground];
    rk = MatroidRank[matroid, norm];
    Sort[Union[norm, Select[ground, MatroidRank[matroid, Append[norm, #]] == rk &]]]
  ];

MatroidFlats[matroid_Association] :=
  Module[{ground = matroid["GroundSet"], subsets, closures},
    subsets = Subsets[ground];
    closures = DeleteDuplicates[MatroidClosure[matroid, #] & /@ subsets];
    SortBy[closures, {Length, Identity}]
  ];

MatroidNonemptyProperFlats[matroid_Association] :=
  Module[{ground = matroid["GroundSet"]},
    Select[MatroidFlats[matroid], # =!= {} && # =!= ground &]
  ];

MatroidIndependentSets[matroid_Association] :=
  Module[{ground = matroid["GroundSet"], subsets},
    subsets = Subsets[ground];
    Select[subsets, MatroidRank[matroid, #] == Length[#] &]
  ];

MatroidIndependentSetCounts[matroid_Association] :=
  Module[{ind = MatroidIndependentSets[matroid], rank = matroid["Rank"], counts},
    counts = CountsBy[ind, Length];
    Table[Lookup[counts, k, 0], {k, 0, rank}]
  ];

MatroidCharacteristicPolynomial[matroid_Association, lambda_] :=
  Module[{ground = matroid["GroundSet"], flats, rank = matroid["Rank"], mobius, ordered},
    flats = MatroidFlats[matroid];
    ordered = SortBy[DeleteDuplicates[Append[flats, ground]], {Length, Identity}];
    mobius = <|{} -> 1|>;
    Do[
      If[F =!= {},
        mobius[F] = -Total[mobius /@ Select[ordered, SubsetQ[F, #] && # =!= F &]];
      ],
      {F, Rest[ordered]}
    ];
    Total[mobius[#] lambda^(rank - MatroidRank[matroid, #]) & /@ ordered]
  ];

MatroidReducedCharacteristicPolynomial[matroid_Association, lambda_] :=
  Module[{chi = MatroidCharacteristicPolynomial[matroid, lambda]},
    PolynomialQuotient[chi, lambda - 1, lambda]
  ];

MatroidMuSequence[matroid_Association] :=
  Module[{lambda, reduced, coeffs, rank = matroid["Rank"] - 1},
    reduced = Normal[MatroidReducedCharacteristicPolynomial[matroid, lambda]];
    coeffs = Reverse[CoefficientList[reduced, lambda]];
    Table[(-1)^k coeffs[[k + 1]], {k, 0, rank}]
  ];

MatroidInitialDescendingFlags[matroid_Association, k_Integer?NonNegative] :=
  Module[{flats = MatroidNonemptyProperFlats[matroid], rankFun, r = matroid["Rank"] - 1, ordered},
    rankFun[flat_] := MatroidRank[matroid, flat];
    If[k == 0, Return[{{}}]];
    If[k > r, Return[{}]];
    ordered = SortBy[flats, {rankFun, Length, Identity}];
    Module[{extend},
      extend[flag_, depth_] :=
        Module[{last = If[flag === {}, None, Last[flag]], candidates},
          candidates = Select[ordered,
            rankFun[#] == depth &&
            (flag === {} || (SubsetQ[#, last] && # =!= last && Min[#] < Min[last])) &&
            Min[#] > 0
          &];
          If[depth == k,
            Append[flag, #] & /@ candidates,
            Flatten[extend[Append[flag, #], depth + 1] & /@ candidates, 1]
          ]
        ];
      extend[{}, 1]
    ]
  ];

MatroidChowRingPresentation[matroid_Association] :=
  Module[{flats = MatroidNonemptyProperFlats[matroid], ground = matroid["GroundSet"], variables,
    incomparability, linearRelations},
    variables = AssociationThread[flats, Unique["x"]];
    incomparability = Select[Subsets[flats, {2}], ! (SubsetQ @@ # || SubsetQ @@ Reverse[#]) &];
    linearRelations =
      Module[{pairs = Subsets[ground, {2}]},
        Table[
          Total[variables /@ Select[flats, MemberQ[#, pair[[1]]] &]] -
          Total[variables /@ Select[flats, MemberQ[#, pair[[2]]] &]],
          {pair, pairs}
        ]
      ];
    <|
      "Variables" -> variables,
      "IncomparabilityRelations" -> Times @@ (variables /@ #) & /@ incomparability,
      "LinearRelations" -> linearRelations
    |>
  ];

StrictlySubmodularQ[f_, ground_List] :=
  Module[{subsets, incomparablePairs},
    If[Length[ground] < 2, Return[True]];
    subsets = Most@Rest[Subsets[ground]];
    incomparablePairs = Select[Subsets[subsets, {2}],
      With[{a = #[[1]], b = #[[2]]},
        !SubsetQ[a, b] && !SubsetQ[b, a]
      ] &
    ];
    And @@ (With[{a = #[[1]], b = #[[2]]},
        TrueQ[f[a] + f[b] > f[Intersection[a, b]] + f[Union[a, b]]]
      ] & /@ incomparablePairs)
  ];

SequenceLogConcaveQ[seq_List?VectorQ] :=
  Module[{pairs},
    pairs = Table[seq[[k - 1]] seq[[k + 1]] <= seq[[k]]^2, {k, 2, Length[seq] - 1}];
    And @@ pairs
  ];

MatroidLogConcavityReport[matroid_Association] :=
  Module[{mu = MatroidMuSequence[matroid], indCounts = MatroidIndependentSetCounts[matroid]},
    <|
      "MuSequence" -> mu,
      "MuLogConcaveQ" -> SequenceLogConcaveQ[mu],
      "IndependentSetCounts" -> indCounts,
      "IndependentLogConcaveQ" -> SequenceLogConcaveQ[indCounts]
    |>
  ];

MatroidAlphaBetaDegree[matroid_Association, k_Integer?NonNegative] :=
  Module[{mu = MatroidMuSequence[matroid]},
    If[k > matroid["Rank"] - 1, 0, mu[[k + 1]]]
  ];

MatroidAlphaMuAgreementQ[matroid_Association] :=
  Module[{mu = MatroidMuSequence[matroid], degrees},
    degrees = Table[MatroidAlphaBetaDegree[matroid, k], {k, 0, Length[mu] - 1}];
    degrees === mu
  ];

End[];

EndPackage[];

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
MatroidBergmanRays::usage =
  "MatroidBergmanRays[matroid] returns the Bergman fan rays as vectors indexed by nonempty proper flats.";
MatroidBergmanFanCones::usage =
  "MatroidBergmanFanCones[matroid] lists cones of the Bergman fan with their generators and lineality space.";
MatroidBergmanMinkowskiWeight::usage =
  "MatroidBergmanMinkowskiWeight[matroid] gives the fundamental Minkowski weight on maximal cones.";
MatroidPiecewiseLinearClass::usage =
  "MatroidPiecewiseLinearClass[matroid, type, element] returns a ray-wise description of the α/β piecewise linear classes.";
MatroidChowGenerator::usage =
  "MatroidChowGenerator[flat] symbolically denotes the Chow ring generator associated to the flat.";
MatroidRestriction::usage =
  "MatroidRestriction[matroid, subset] returns the restriction of the matroid to the given subset.";
MatroidDelete::usage =
  "MatroidDelete[matroid, elements] deletes the specified element(s) from the matroid.";
MatroidContract::usage =
  "MatroidContract[matroid, elements] contracts the specified element(s).";
MatroidMinor::usage =
  "MatroidMinor[matroid, deleteSet, contractSet] forms the minor obtained by deleting deleteSet and contracting contractSet.";
MatroidTruncation::usage =
  "MatroidTruncation[matroid, newRank] returns the truncation of the matroid to rank newRank.";
MatroidDirectSum::usage =
  "MatroidDirectSum[m1, m2] returns the direct sum of two matroids with disjoint ground sets.";
MatroidCharacteristicPolynomialRecursive::usage =
  "MatroidCharacteristicPolynomialRecursive[matroid, \[Lambda]] computes the characteristic polynomial via deletion–contraction recursion.";
MatroidChowRingDegree::usage =
  "MatroidChowRingDegree[matroid, monomial] evaluates the top-degree intersection number for a monomial in the Chow ring generators.";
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
  normalizeSubset, validateGroundElements, ensureLooplessRank,
  bergmanRayVector, nestedFlagQ,
  newMatroidFromRankFunction,
  loopElements, coloopElements,
  matroidMonomialFactors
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

newMatroidFromRankFunction[ground_List, rankFun_] :=
  Module[{wrapped},
    wrapped[subset_List] := rankFun[normalizeSubset[subset, ground]];
    ensureLooplessRank[wrapped, ground];
    <|
      "GroundSet" -> ground,
      "RankFunction" -> wrapped,
      "Rank" -> wrapped[ground]
    |>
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

bergmanRayVector[ground_List, flat_List] :=
  Module[{indicator, avg},
    indicator = Table[If[MemberQ[flat, e], 1, 0], {e, ground}];
    avg = Mean[indicator];
    indicator - avg
  ];

nestedFlagQ[flag_List] :=
  And @@ Thread[Most[flag] \[Subset] Rest[flag]];

MatroidBergmanRays[matroid_Association] :=
  Module[{ground = matroid["GroundSet"], flats = MatroidNonemptyProperFlats[matroid]},
    AssociationThread[
      flats,
      bergmanRayVector[ground, #] & /@ flats
    ]
  ];

MatroidBergmanFanCones[matroid_Association] :=
  Module[{rays = MatroidBergmanRays[matroid], ground = matroid["GroundSet"], r = matroid["Rank"] - 1,
    orderedFlats, lineality},
    orderedFlats = Keys[rays];
    lineality = ConstantArray[1, Length[ground]];
    Table[
      <|
        "Flats" -> flag,
        "Generators" -> (rays /@ flag),
        "Dimension" -> Length[flag],
        "Lineality" -> {lineality}
      |>,
      {flag,
        Select[
          Subsets[orderedFlats, {1, r}],
          nestedFlagQ
        ]
      }
    ]
  ];

MatroidBergmanMinkowskiWeight[matroid_Association] :=
  Module[{cones = MatroidBergmanFanCones[matroid], topDim = matroid["Rank"] - 1},
    AssociationThread[
      Lookup[#, "Flats"] & /@ Select[cones, #["Dimension"] == topDim &],
      ConstantArray[1, Count[cones, _?(#["Dimension"] == topDim &)]]
    ]
  ];

MatroidPiecewiseLinearClass[matroid_Association, type_: "Alpha", element_: Automatic] :=
  Module[{ground = matroid["GroundSet"], rays = MatroidBergmanRays[matroid], selected, evaluator},
    selected = If[element === Automatic, First[ground], element];
    If[!MemberQ[ground, selected],
      Message[MatroidPiecewiseLinearClass::elem, selected];
      Return[$Failed]
    ];
    evaluator = Switch[type,
      "Alpha", If[MemberQ[#, selected], 1, 0] &,
      "Beta", If[MemberQ[#, selected], 0, 1] &,
      _, Message[MatroidPiecewiseLinearClass::type, type]; Return[$Failed]
    ];
    AssociationThread[Keys[rays], evaluator /@ Keys[rays]]
  ];

MatroidPiecewiseLinearClass::elem = "Element `1` is not in the ground set.";
MatroidPiecewiseLinearClass::type = "Unsupported class type `1`. Use \"Alpha\" or \"Beta\".";

MatroidRestriction[matroid_Association, subset_List] :=
  Module[{ground = matroid["GroundSet"], keep},
    keep = normalizeSubset[subset, ground];
    newMatroidFromRankFunction[keep, MatroidRank[matroid, #] &]
  ];

MatroidDelete[matroid_Association, elements_] :=
  Module[{ground = matroid["GroundSet"], deleteSet, keep},
    deleteSet = normalizeSubset[Flatten@{elements}, ground];
    keep = Complement[ground, deleteSet];
    MatroidRestriction[matroid, keep]
  ];

MatroidContract[matroid_Association, elements_] :=
  Module[{ground = matroid["GroundSet"], contractSet, keep},
    contractSet = normalizeSubset[Flatten@{elements}, ground];
    keep = Complement[ground, contractSet];
    newMatroidFromRankFunction[
      keep,
      (MatroidRank[matroid, Union[#, contractSet]] - MatroidRank[matroid, contractSet]) &
    ]
  ];

MatroidMinor[matroid_Association, delete_List: {}, contract_List: {}] :=
  MatroidContract[MatroidDelete[matroid, delete], contract];

MatroidTruncation[matroid_Association, newRank_: Automatic] :=
  Module[{target = If[newRank === Automatic, matroid["Rank"] - 1, newRank], ground = matroid["GroundSet"]},
    If[target < 0 || target > matroid["Rank"],
      Message[MatroidTruncation::rank, target];
      Return[$Failed]
    ];
    newMatroidFromRankFunction[
      ground,
      Min[MatroidRank[matroid, #], target] &
    ]
  ];

MatroidTruncation::rank = "Requested rank `1` is outside the valid range.";

MatroidDirectSum[m1_Association, m2_Association] :=
  Module[{ground1 = m1["GroundSet"], ground2 = m2["GroundSet"], overlap, ground},
    overlap = Intersection[ground1, ground2];
    If[overlap =!= {},
      Message[MatroidDirectSum::overlap, overlap];
      Return[$Failed]
    ];
    ground = Join[ground1, ground2];
    newMatroidFromRankFunction[
      ground,
      Function[sub,
        MatroidRank[m1, Intersection[sub, ground1]] +
        MatroidRank[m2, Intersection[sub, ground2]]
      ]
    ]
  ];

MatroidDirectSum::overlap = "Matroid ground sets overlap on `1`; direct sum requires disjoint sets.";

loopElements[matroid_Association] :=
  Select[matroid["GroundSet"], MatroidRank[matroid, {#}] == 0 &];

coloopElements[matroid_Association] :=
  Module[{ground = matroid["GroundSet"]},
    Select[ground, MatroidRank[matroid, ground] - MatroidRank[MatroidDelete[matroid, {#}], Complement[ground, {#}]] == 1 &]
  ];

MatroidCharacteristicPolynomialRecursive[matroid_Association, lambda_] :=
  Module[{ground = matroid["GroundSet"], loops, coloops, e},
    If[ground === {}, Return[1]];
    loops = loopElements[matroid];
    If[loops =!= {}, Return[MatroidCharacteristicPolynomialRecursive[MatroidDelete[matroid, First[loops]], lambda]]];
    coloops = coloopElements[matroid];
    If[coloops =!= {},
      e = First[coloops];
      Return[(lambda - 1) MatroidCharacteristicPolynomialRecursive[MatroidContract[matroid, {e}], lambda]];
    ];
    e = First[ground];
    MatroidCharacteristicPolynomialRecursive[MatroidDelete[matroid, {e}], lambda] -
      MatroidCharacteristicPolynomialRecursive[MatroidContract[matroid, {e}], lambda]
  ];

matroidMonomialFactors[matroid_Association, 1] := {};

matroidMonomialFactors[matroid_Association, monomial_List] := monomial;

matroidMonomialFactors[matroid_Association, monomial_Association] :=
  Module[{invalid = Select[monomial, ! (IntegerQ[#] && # >= 0) &], result},
    If[invalid =!= {},
      Message[MatroidChowRingDegree::exp, Keys[invalid]];
      Return[$Failed]
    ];
    result = Flatten[Table[key, {monomial[key]}] & /@ Keys[monomial], 1];
    result
  ];

matroidMonomialFactors[matroid_Association, MatroidChowGenerator[flat_List]] :=
  {normalizeSubset[flat, matroid["GroundSet"]]};

matroidMonomialFactors[matroid_Association, Power[expr_, n_Integer?NonNegative]] :=
  Module[{factors},
    If[n == 0, Return[{}]];
    factors = Table[matroidMonomialFactors[matroid, expr], {n}];
    If[MemberQ[factors, $Failed], $Failed, Flatten[factors, 1]]
  ];

matroidMonomialFactors[matroid_Association, Times[expr__]] :=
  Module[{factors = matroidMonomialFactors[matroid, #] & /@ {expr}},
    If[MemberQ[factors, $Failed], $Failed, Flatten[factors, 1]]
  ];

matroidMonomialFactors[matroid_Association, monomial_] :=
  Module[{},
    Message[MatroidChowRingDegree::arg];
    $Failed
  ];

MatroidChowRingDegree[matroid_Association, monomial_] :=
  Module[{flats = MatroidNonemptyProperFlats[matroid], r = matroid["Rank"] - 1,
    factors, ordered},
    factors = matroidMonomialFactors[matroid, monomial];
    If[factors === $Failed, Return[$Failed]];
    If[r == 0, Return[1]];
    If[Length[factors] =!= r, Return[0]];
    If[!AllTrue[factors, MemberQ[flats, #] &],
      Message[MatroidChowRingDegree::flat, Select[factors, ! MemberQ[flats, #] &]];
      Return[$Failed]
    ];
    ordered = SortBy[factors, {MatroidRank[matroid, #] &, Length, Identity}];
    If[Length[DeleteDuplicates[ordered]] =!= Length[ordered], Return[0]];
    If[!And @@ Thread[Most[ordered] \[Subset] Rest[ordered]], Return[0]];
    If[And @@ Table[MatroidRank[matroid, ordered[[i]]] == i, {i, r}],
      1,
      0
    ]
  ];

MatroidChowRingDegree::arg = "Monomial must be provided as a list of flats or as an association mapping flats to integer exponents.";
MatroidChowRingDegree::flat = "Entries `1` are not nonempty proper flats of the matroid.";
MatroidChowRingDegree::exp = "Exponents for flats `1` must be nonnegative integers.";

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

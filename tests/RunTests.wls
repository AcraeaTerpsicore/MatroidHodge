(*
  Test runner for MatroidHodge package.
*)

Get[FileNameJoin[{DirectoryName[$ScriptCommandLine[[1]]], "..", "src", "MatroidHodge", "MatroidHodge.wl"}]];

uniformBases = Subsets[Range[0, 3], {3}];
uniformM = MatroidFromBases[uniformBases];
ground = uniformM["GroundSet"];

chiBySubsetDefinition[\[Lambda]_] :=
  Total[(-1)^Length[#] \[Lambda]^(MatroidRank[uniformM, ground] - MatroidRank[uniformM, #]) & /@
    Subsets[ground]];
flagCounts = Table[Length[MatroidInitialDescendingFlags[uniformM, k]], {k, 0, uniformM["Rank"] - 1}];

linearRelationCount[presentation_] := Module[{pairs},
  pairs = Subsets[ground, {2}];
  Length[presentation["LinearRelations"]] == Length[pairs]
];

tests = {
  VerificationTest[MatroidRank[uniformM, ground] == 3, True, TestID -> "Rank of ground set"],
  VerificationTest[MatroidClosure[uniformM, {0, 1}] == {0, 1}, True, TestID -> "Closure of independent set"],
  VerificationTest[
    Sort[MatroidFlats[uniformM]] == Sort[{{}, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2, 3}}],
    True,
    TestID -> "Flats enumeration"
  ],
  VerificationTest[
    And @@ (MatroidCharacteristicPolynomial[uniformM, #] == chiBySubsetDefinition[#] & /@ Range[1, 4]),
    True,
    TestID -> "Characteristic polynomial agreement"
  ],
  VerificationTest[
    MatroidMuSequence[uniformM] == flagCounts,
    True,
    TestID -> "Mu sequence via flags"
  ],
  VerificationTest[
    MatroidAlphaMuAgreementQ[uniformM],
    True,
    TestID -> "Alpha/Beta degrees match mu"
  ],
  VerificationTest[
    Sort[Keys[MatroidBergmanRays[uniformM]]] == Sort[MatroidNonemptyProperFlats[uniformM]],
    True,
    TestID -> "Bergman rays indexed by flats"
  ],
  VerificationTest[
    Module[{cones = MatroidBergmanFanCones[uniformM], dim = uniformM["Rank"] - 1},
      AllTrue[cones, And @@ Thread[Most[#["Flats"]] \[Subset] Rest[#["Flats"]]] &] &&
      Count[cones, _?(#["Dimension"] == dim &)] > 0
    ],
    True,
    TestID -> "Bergman fan cones"
  ],
  VerificationTest[
    With[{weights = MatroidBergmanMinkowskiWeight[uniformM]},
      And @@ (weights[#] == 1 & /@ Keys[weights])
    ],
    True,
    TestID -> "Minkowski weights on maximal cones"
  ],
  VerificationTest[
    With[{alpha = MatroidPiecewiseLinearClass[uniformM, "Alpha", 1], beta = MatroidPiecewiseLinearClass[uniformM, "Beta", 1]},
      alpha[{1}] == 1 && beta[{1}] == 0
    ],
    True,
    TestID -> "Piecewise linear alpha/beta values"
  ],
  VerificationTest[
    MatroidChowRingDegree[uniformM, {{0}, {0, 1}}] == 1,
    True,
    TestID -> "Chow ring degree for flag monomial"
  ],
  VerificationTest[
    MatroidChowRingDegree[uniformM, {{0}, {0}}] == 0,
    True,
    TestID -> "Chow ring degree detects nilpotence"
  ],
  VerificationTest[
    MatroidChowRingDegree[uniformM, <|{0} -> 1, {0, 2} -> 1|>] == 1,
    True,
    TestID -> "Chow ring degree association input"
  ],
  VerificationTest[
    MatroidChowRingDegree[uniformM, MatroidChowGenerator[{0}] * MatroidChowGenerator[{0, 1}]] == 1,
    True,
    TestID -> "Chow ring degree generator expression"
  ],
  VerificationTest[
    MatroidChowRingDegree[uniformM, MatroidChowGenerator[{0}]^2] == 0,
    True,
    TestID -> "Chow ring degree power expression"
  ],
  VerificationTest[
    Simplify[MatroidCharacteristicPolynomialRecursive[uniformM, \[Lambda]] - MatroidCharacteristicPolynomial[uniformM, \[Lambda]]] == 0,
    True,
    TestID -> "Characteristic polynomial via recursion"
  ],
  VerificationTest[
    Simplify[
      MatroidCharacteristicPolynomial[uniformM, \[Lambda]] -
      (MatroidCharacteristicPolynomial[MatroidDelete[uniformM, {0}], \[Lambda]] -
       MatroidCharacteristicPolynomial[MatroidContract[uniformM, {0}], \[Lambda]])
    ] == 0,
    True,
    TestID -> "Deletion-contraction identity"
  ],
  VerificationTest[
    Module[{tr = MatroidTruncation[uniformM, 2], ref = MatroidFromBases[Subsets[Range[0, 3], {2}]]},
      tr["Rank"] == 2 && Simplify[MatroidCharacteristicPolynomial[tr, \[Lambda]] - MatroidCharacteristicPolynomial[ref, \[Lambda]]] == 0
    ],
    True,
    TestID -> "Truncation characteristic polynomial"
  ],
  VerificationTest[
    Module[{mA = MatroidFromBases[{{0}, {1}}], mB = MatroidFromBases[Subsets[{2, 3, 4}, {2}]], direct},
      direct = MatroidDirectSum[mA, mB];
      Simplify[
        MatroidCharacteristicPolynomial[direct, \[Lambda]] -
        Expand[MatroidCharacteristicPolynomial[mA, \[Lambda]] MatroidCharacteristicPolynomial[mB, \[Lambda]]]
      ] == 0
    ],
    True,
    TestID -> "Direct sum characteristic polynomial"
  ],
  VerificationTest[
    (MatroidLogConcavityReport[uniformM]["MuLogConcaveQ"] && MatroidLogConcavityReport[uniformM]["IndependentLogConcaveQ"]),
    True,
    TestID -> "Log-concavity report"
  ],
  VerificationTest[
    StrictlySubmodularQ[(Length[#] (Length[ground] - Length[#])) &, ground],
    True,
    TestID -> "Strict submodularity check"
  ],
  VerificationTest[
    With[{presentation = MatroidChowRingPresentation[uniformM]},
      Length[presentation["Variables"]] == Length[MatroidNonemptyProperFlats[uniformM]] &&
      linearRelationCount[presentation]
    ],
    True,
    TestID -> "Chow ring presentation dimensions"
  ],
  VerificationTest[
    SequenceLogConcaveQ[MatroidIndependentSetCounts[uniformM]],
    True,
    TestID -> "Independent counts log-concave"
  ]
};

report = TestReport[tests];
Print[report];

If[report["TestsFailed"] == 0,
  Exit[0],
  Exit[1]
];

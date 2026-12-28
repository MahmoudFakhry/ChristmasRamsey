module

public import ChristmasAffineBook
public import AffinePair
public import ChristmasAffinePairChain
public import ChristmasAffinePairRows1238
public import ChristmasAffinePairRows1260
public import ChristmasAffinePairRows1279
public import ChristmasAffinePairRows1295
public import ChristmasAffinePairRows1310
public import ChristmasAffinePairRows1326
public import ChristmasAffinePairRows1338
public import ChristmasAffinePairRows1352
public import ChristmasAffinePairRows1368
public import ChristmasAffinePairRows1379
public import ChristmasAffinePairRows1392
public import ChristmasAffinePairRows1408

@[expose] public section


namespace Page.Affine

theorem pair_records :
    ∀ i : ℕ, 1238 ≤ i → i ≤ 1588 → PairProof data 4467 i := by
  have checked : dualRows data 4467 1238 1589 :=
    (dualAppend (dualAppend (dualAppend dualBlock1238
    (dualAppend dualBlock1285
    dualBlock1321))
    (dualAppend dualBlock1345
    (dualAppend dualBlock1368
    dualBlock1390)))
    (dualAppend (dualAppend dualBlock1414
    (dualAppend dualBlock1460
    dualBlock1497))
    (dualAppend dualBlock1520
    (dualAppend dualBlock1543
    dualBlock1564))))
  intro i hlo hhi
  exact checked i hlo (Nat.lt_succ_of_le hhi)

end Page.Affine

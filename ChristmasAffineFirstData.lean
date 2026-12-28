module

public import ChristmasAffineBook
public import AffineLinear
public import ChristmasAffineFirstRows0
public import ChristmasAffineFirstRows1
public import ChristmasAffineFirstRows2
public import ChristmasAffineFirstRows3
public import ChristmasAffineFirstRows4
public import ChristmasAffineFirstRows5
public import ChristmasAffineFirstRows6
public import ChristmasAffineFirstRows7

@[expose] public section


/-! Single-column certificates including intermediate supports. -/
namespace Page.Affine

theorem first_records : ∀ i : ℕ, 1 ≤ i → i ≤ 1237 → LinearProof data 4467 i := by
  have h : L6Covers 1 1238 :=
    (l6join (l6join (l6join l6group0 l6group1) (l6join l6group2 l6group3)) (l6join (l6join l6group4 l6group5) (l6join l6group6 l6group7)))
  exact fun i hi hj => h i hi (Nat.lt_succ_of_le hj)

end Page.Affine

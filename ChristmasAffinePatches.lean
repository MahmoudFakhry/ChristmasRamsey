module

public import ChristmasAffineTop

@[expose] public section


/-!
Coverage for the ordered three-colour region, adapting the midpoint
argument in LowCover. The cap and the two ordering inequalities give
the three barycentric coordinates in a single root triangle.
-/

noncomputable section
namespace Page.Affine
namespace L10

private abbrev Vertex := Col → ℚ

private def Covers (x y z : Vertex) : Prop :=
  ∀ (p : Rates) (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
    (∀ j, p j = a * toRates x j + b * toRates y j + c * toRates z j) →
    ∃ i, Contains (patches i) p

private theorem leaf (i : Fin 93) {x y z : Vertex}
    (h : ∀ j, x j = (patches i).verts 0 j ∧ y j = (patches i).verts 1 j ∧
      z j = (patches i).verts 2 j) : Covers x y z := by
  have hx : x = (patches i).verts 0 := funext fun j => (h j).1
  have hy : y = (patches i).verts 1 := funext fun j => (h j).2.1
  have hz : z = (patches i).verts 2 := funext fun j => (h j).2.2
  rw [hx, hy, hz]
  intro p a b c ha hb hc hs hp
  exact ⟨i, a, b, c, ha, hb, hc, hs, hp⟩

private def mid (x y : Vertex) : Vertex := fun j => (x j + y j) / 2

private theorem mid_cast (x y : Vertex) (j : Col) :
    toRates (mid x y) j = (toRates x j + toRates y j) / 2 := by
  simp [toRates, mid]


private theorem split01 {x y z : Vertex} (l : Covers (mid x y) y z) (r : Covers x (mid x y) z) :
    Covers x y z := by
  intro p a b c ha hb hc hs hp
  rcases le_total a b with h | h
  · apply l p (2 * a) (b - a) c (by positivity) (sub_nonneg.mpr h) hc (by linarith only [hs])
    intro j
    rw [hp, mid_cast]
    ring
  · apply r p (a - b) (2 * b) c (sub_nonneg.mpr h) (by positivity) hc (by linarith only [hs])
    intro j
    rw [hp, mid_cast]
    ring

private theorem cycle {x y z : Vertex} (h : Covers y z x) : Covers x y z := by
  intro p a b c ha hb hc hs hp
  apply h p b c a hb hc ha (by linarith only [hs])
  intro j
  rw [hp]
  ring

private theorem split12 {x y z : Vertex} (l : Covers x (mid y z) z) (r : Covers x y (mid y z)) :
    Covers x y z :=
  cycle (split01 (cycle (cycle l)) (cycle (cycle r)))

-- The rotation presents the edge in order (2,0), so the children swap.
private theorem split02 {x y z : Vertex} (l : Covers (mid z x) y z) (r : Covers x y (mid z x)) :
    Covers x y z :=
  cycle (cycle (split01 (cycle r) (cycle l)))

private def vP := pt 1 1 1 3
private def vQ := pt 7530379476 6234810262 6234810262 20000000000
private def vR := pt 3765189738 3765189738 2469620524 10000000000

-- The first coordinate is the slack in the cap, scaled by 1/(upper - 1/3).
-- The other two are the adjacent differences scaled by their values at Q, R.
private theorem root (cover : Covers vP vQ vR) (p : Rates) (h : OrderedRegion p) :
    ∃ i, Contains (patches i) p := by
  obtain ⟨h₀, h₂₁, h₁₀, _, hs⟩ := h
  have hd : 0 < 3 * upper - 1 := by norm_num [upper]
  apply cover p (3 * (upper - p 0) / (3 * upper - 1))
    (2 * (p 0 - p 1) / (3 * upper - 1)) ((p 1 - p 2) / (3 * upper - 1))
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₀)) hd.le
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁₀)) hd.le
  · exact div_nonneg (sub_nonneg.mpr h₂₁) hd.le
  · rw [← add_div, ← add_div, div_eq_iff hd.ne']
    linarith only [hs]
  · intro j
    fin_cases j <;> norm_num [vP, vQ, vR, pt, toRates, upper] <;> linarith! only [hs]

private theorem vertices : ∀ i j, OrderedRegion (toRates ((patches i).verts j)) := by
  have rat : ∀ i j, let u := (patches i).verts j
      u 0 ≤ 3765189738 / 10000000000 ∧ u 2 ≤ u 1 ∧ u 1 ≤ u 0 ∧ 24 / 100 < u 2 ∧
      u 0 + u 1 + u 2 = 1 := by decide +kernel
  intro i j
  obtain ⟨hu, h₂₁, h₁₀, hl, hs⟩ := rat i j
  refine ⟨?_, Rat.cast_le.mpr h₂₁, Rat.cast_le.mpr h₁₀, ?_, ?_⟩
  · have h := (Rat.cast_le (K := ℝ)).mpr hu
    norm_num [toRates, upper] at h ⊢
    exact h
  · have h := (Rat.cast_lt (K := ℝ)).mpr hl
    norm_num [toRates] at h ⊢
    exact h
  · unfold toRates
    exact_mod_cast hs

-- The first child replaces the lower indexed endpoint of each bisected edge.
-- Check the ordered triple of vertices at every leaf of the supplied tree.
private theorem subdivision : Covers vP vQ vR := by
  refine split02
    (split12
      (split02
        (split12 (leaf 0 ?_) (leaf 1 ?_))
        (split01 (leaf 2 ?_) (leaf 3 ?_)))
      (split01
        (split12
          (leaf 4 ?_)
          (split01
            (split12 (leaf 5 ?_) (split01 (split12 (leaf 6 ?_) (split01 (split12 (leaf 7 ?_) (leaf 8 ?_)) (leaf 9 ?_))) (leaf 10 ?_)))
            (leaf 11 ?_)))
        (split12 (leaf 12 ?_) (leaf 13 ?_))))
    (split01
      (split12
        (split02
          (leaf 14 ?_)
          (split01 (leaf 15 ?_) (split02 (leaf 16 ?_) (leaf 17 ?_))))
        (split12
          (split02 (leaf 18 ?_) (split01 (leaf 19 ?_) (leaf 20 ?_)))
          (split01
            (split01 (split12 (leaf 21 ?_) (leaf 22 ?_)) (leaf 23 ?_))
            (split02 (leaf 24 ?_) (leaf 25 ?_)))))
      (split02
        (split12
          (split02 (leaf 26 ?_) (leaf 27 ?_))
          (split01 (split12 (leaf 28 ?_) (leaf 29 ?_)) (leaf 30 ?_)))
        (split01
          (split12 (split02 (leaf 31 ?_) (leaf 32 ?_)) (leaf 33 ?_))
          (split02
            (split12 (split02 (leaf 34 ?_) (leaf 35 ?_)) (split01 (leaf 36 ?_) (leaf 37 ?_)))
            (split01 (split12 (split02 (leaf 38 ?_) (leaf 39 ?_)) (leaf 40 ?_)) (split02 (split12 (leaf 41 ?_) (leaf 42 ?_)) (split01 (split12 (split02 (leaf 43 ?_) (leaf 44 ?_)) (leaf 45 ?_)) (split02 (split12 (split02 (leaf 46 ?_) (split01 (leaf 47 ?_) (split02 (leaf 48 ?_) (split12 (split02 (split01 (leaf 49 ?_) (split02 (split12 (split02 (split12 (split02 (split12 (split02 (leaf 50 ?_) (split01 (leaf 51 ?_) (split02 (split12 (split02 (leaf 52 ?_) (leaf 53 ?_)) (leaf 54 ?_)) (leaf 55 ?_)))) (leaf 56 ?_)) (leaf 57 ?_)) (leaf 58 ?_)) (leaf 59 ?_)) (leaf 60 ?_)) (split12 (split02 (split01 (leaf 61 ?_) (split02 (leaf 62 ?_) (leaf 63 ?_))) (leaf 64 ?_)) (leaf 65 ?_)))) (split01 (split12 (leaf 66 ?_) (leaf 67 ?_)) (leaf 68 ?_))) (split01 (leaf 69 ?_) (split02 (leaf 70 ?_) (leaf 71 ?_))))))) (split01 (leaf 72 ?_) (split01 (leaf 73 ?_) (split02 (leaf 74 ?_) (split01 (split12 (leaf 75 ?_) (leaf 76 ?_)) (leaf 77 ?_)))))) (split01 (split12 (split02 (split12 (split02 (leaf 78 ?_) (leaf 79 ?_)) (leaf 80 ?_)) (split01 (leaf 81 ?_) (leaf 82 ?_))) (split01 (leaf 83 ?_) (split02 (leaf 84 ?_) (leaf 85 ?_)))) (split02 (split12 (split02 (split12 (leaf 86 ?_) (leaf 87 ?_)) (leaf 88 ?_)) (leaf 89 ?_)) (split12 (leaf 90 ?_) (split01 (leaf 91 ?_) (leaf 92 ?_)))))))))))))
  all_goals decide +kernel

end L10

open L10 in
/-- The 93 patches cover the ordered region and all their vertices lie in it. -/
theorem patch_cover : PatchClaim :=
  ⟨root subdivision, vertices⟩

end Page.Affine

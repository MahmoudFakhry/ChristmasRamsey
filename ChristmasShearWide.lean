module

public import AffData

@[expose] public section


/-! The slice argument in Lebedev's AffGeometry enlarged to radius 510.
The 512 bounds in the original slice certificates suffice without changes. -/
open Finset Real
noncomputable section
namespace Page.Affine.Widened

private theorem term_swap (x y z : ℝ) (i j k : ℕ) (n : ℝ) :
    term x y z i j k n = term x z y i j k n := by
  unfold term
  ring

private theorem Q_swap (x y z : ℝ) : Q x y z = Q x z y := by
  simp only [Q, term_swap x y z]

/-- A point in the closed interval of length d starting at u.
Use parameter zero when the interval collapses. -/
private theorem unit_parameter {u d y : ℝ} (lo : u ≤ y) (hi : y ≤ u + d) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ u + e*d = y := by
  rcases eq_or_lt_of_le (show 0 ≤ d by linarith) with hd | hd
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · refine ⟨(y-u)/d, div_nonneg (sub_nonneg.mpr lo) hd.le, (div_le_one hd).mpr ?_, ?_⟩
    · linarith
    · rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- For a ≤ b ≤ c the shifted first coordinate can be a, b or c.
These are precisely orientations 0, 1 and 2. -/
private theorem sorted_slices (cert : SliceClaim) {a b c : ℝ}
    (ha : -512 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 512) :
    Q (a-0.075) b c < rhs a ((b+c)/2) ∧
    Q (b-0.075) a c < rhs a ((b+c)/2) ∧
    Q (c-0.075) a b < rhs a ((b+c)/2) := by
  let t := (b+c)/2
  have hbt : b ≤ t := by dsimp [t]; linarith
  have htc : t ≤ c := by dsimp [t]; linarith
  have hs (o : Fin 3) := cert o a t
  obtain ⟨e, e0, e1, he⟩ := unit_parameter (d := t-a) hab (by linarith)
  -- Reflect the lower half across t. This also works for a = b = c.
  have hhigh : a + (1+(1-e))*(t-a) = c := by
    rw [add_mul, sub_mul, one_mul]
    dsimp [t] at he ⊢
    linarith
  have hlow : a + (0+e)*(t-a) = b := by rw [zero_add, he]
  have hcb : 2*t - b = c := by dsimp [t]; ring
  have hbc' : 2*t - c = b := by dsimp [t]; ring
  have h0 := hs 0 e ha (hab.trans hbt) (htc.trans hc) e0 e1
  have h1 := hs 1 e ha (hab.trans hbt) (htc.trans hc) e0 e1
  have h2 := hs 2 (1-e) ha (hab.trans hbt) (htc.trans hc)
    (sub_nonneg.mpr e1) (sub_le_self _ e0)
  dsimp [slice] at h0 h1 h2
  rw [hlow, hcb] at h0 h1
  rw [hhigh, hbc'] at h2
  exact ⟨h0, h1, h2⟩

/-- Only the last two arguments of the unshifted polynomial may be exchanged. -/
private theorem pair_slices (cert : SliceClaim) {a b c : ℝ}
    (ha : -512 ≤ a) (hab : a ≤ b) (hac : a ≤ c) (hb : b ≤ 512) (hc : c ≤ 512) :
    Q (a-0.075) b c < rhs a ((b+c)/2) ∧
    Q (b-0.075) a c < rhs a ((b+c)/2) := by
  rcases le_total b c with h | h
  · have hs := sorted_slices cert ha hab h hc
    exact ⟨hs.1, hs.2.1⟩
  · have hs := sorted_slices cert ha hac h hb
    rw [Q_swap (a-0.075), add_comm b c]
    exact ⟨hs.1, hs.2.2⟩

/-- For fixed sum, the active exponent increases with the selected coordinate
(slope 1 - 0.292). Only the two extra payments at the minimum are needed. -/
private theorem rhs_le_tests (x : Rates) (i c : Col) (h : shifted x i ≤ shifted x c) :
    rhs (shifted x i) (((∑ j, shifted x j) - shifted x i)/2) ≤
      activeValue x c + ∑ j, extraValue x j := by
  have ha : activeValue x i ≤ activeValue x c := by
    unfold activeValue
    exact Real.exp_le_exp.mpr (by linarith only [h])
  have he : extraValue x i ≤ ∑ j, extraValue x j := by
    apply single_le_sum (fun j _ => ?_) (mem_univ i)
    unfold extraValue
    positivity
  apply le_trans _ (add_le_add ha he)
  apply le_of_eq
  unfold rhs activeValue extraValue
  ring_nf

private theorem shifted_box (x : Rates) (hx : ∀ j, |x j| ≤ 510) (i : Col) :
    -512 ≤ shifted x i ∧ shifted x i ≤ 512 := by
  obtain ⟨lo, hi⟩ := abs_le.mp (hx i)
  fin_cases i <;> simp [shifted] at lo hi ⊢ <;> constructor <;> linarith

theorem wide (cert : SliceClaim) : ∀ (x : Rates), (∀ i, |x i| ≤ 510) → ∀ c : Col,
  Q (x 0) (x 1) (x 2) < activeValue x c + ∑ i, extraValue x i := by
  intro x hx c
  obtain ⟨i, _, hi⟩ := exists_min_image univ (shifted x) univ_nonempty
  have least (j : Col) := hi j (mem_univ j)
  have box := shifted_box x hx
  have pair (j k : Col) :=
    pair_slices cert (box i).1 (least j) (least k) (box j).2 (box k).2
  apply lt_of_lt_of_le _ (rhs_le_tests x i c (least c))
  have h0 : x 0 = shifted x 0 - 0.075 := (add_sub_cancel_right (x 0) 0.075).symm
  rw [h0, Fin.sum_univ_three]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · rw [show shifted x 0 + shifted x 1 + shifted x 2 - shifted x 0 =
        shifted x 1 + shifted x 2 by ring]
    exact (pair 1 2).1
  · rw [show shifted x 0 + shifted x 1 + shifted x 2 - shifted x 1 =
        shifted x 0 + shifted x 2 by ring]
    exact (pair 0 2).2
  · rw [add_sub_cancel_right, Q_swap]
    exact (pair 0 1).2

end Page.Affine.Widened

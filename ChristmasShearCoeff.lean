module

public import PageScaledExp

@[expose] public section


/-! Exact payments for the three exponentials. All logarithms and exponentials
are certified by the kernel using the repeated-square lower estimate. -/
open Real
noncomputable section
namespace Page.Affine.Cubature

def corner (a b u v : ℝ) : ℝ := u*(a+0.075) + 2*v*b

def edge (a b u v : ℝ) : ℝ := u*b + v*(a+0.075+b)

def fee (a b u v : ℝ) : ℝ :=
  (Real.exp (corner a b u v) + 2 * Real.exp (edge a b u v)) / 3

def total (u v : ℝ) :=
  0.9988 * fee (-0.0154115) 0.0112258 u v + 0.0012 * fee (-1.4886664) (-1.6) u v

private theorem upper (a : ℤ) (n : ℕ) (t : ℝ)
    (ht : t = (a:ℝ)/10^20)
    (h : 10^80 ≤ Page.Checked.expFloor (-a)*n) :
    Real.exp t ≤ (n:ℝ)/10^20 := by
  have he := Page.Checked.expFloor_le (-a)
  rw [Int.cast_neg, neg_div, ← ht, Real.exp_neg] at he
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hh
  have hm := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (n:ℝ)/10^20 by positivity)
  rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos t)] at hm
  refine (one_mul (Real.exp t)).symm.le.trans ((mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans hm)
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith only [hh]

private theorem lower (a : ℤ) (n : ℕ) (t : ℝ)
    (ht : t = (a:ℝ)/10^20)
    (h : n*10^40 ≤ Page.Checked.expFloor a) :
    (n:ℝ)/10^20 ≤ Real.exp t := by
  rw [ht]
  apply le_trans _ (Page.Checked.expFloor_le a)
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem main_cost : 1 * total 1 0.292 ≤ Real.exp 0.0423480730 := by
  have h0 := upper (6614436720000000000) 106838094519858251410 (0.0661443672) (by norm_num) (by decide +kernel)
  have h1 := upper (3190357560000000000) 103241795022402649311 (0.0319035756) (by norm_num) (by decide +kernel)
  have h2 := upper (-234806640000000000000) 9555374642611395802 (-2.3480664) (by norm_num) (by decide +kernel)
  have h3 := upper (-247999058880000000000) 8374401372014926008 (-2.4799905888) (by norm_num) (by decide +kernel)
  have h4 := lower (4234807300000000000) 104325754534383897320 0.0423480730 (by norm_num) (by decide +kernel)
  norm_num [total, fee, corner, edge] at h0 h1 h2 h3 h4 ⊢
  linarith only [h0, h1, h2, h3, h4]

theorem low_cost : 0.0000395 * total (-0.300) 0 ≤ Real.exp (-10.146671016) := by
  have h0 := upper (-1787655000000000000) 98228228762207251334 (-0.0178765500) (by norm_num) (by decide +kernel)
  have h1 := upper (-336774000000000000) 99663792447574244877 (-0.0033677400) (by norm_num) (by decide +kernel)
  have h2 := upper (42409992000000000000) 152821428532685046775 (0.4240999200) (by norm_num) (by decide +kernel)
  have h3 := upper (48000000000000000000) 161607440219289338231 (0.4800000) (by norm_num) (by decide +kernel)
  have h4 := lower (-1014667101600000000000) 3920638209005261 (-10.146671016) (by norm_num) (by decide +kernel)
  norm_num [total, fee, corner, edge] at h0 h1 h2 h3 h4 ⊢
  linarith only [h0, h1, h2, h3, h4]

theorem high_cost : 0.0000005 * total (-0.300) 0.785 ≤ Real.exp (-14.474658762) := by
  have h0 := upper (-25204400000000000) 99974798776042057081 (-0.0002520440) (by norm_num) (by decide +kernel)
  have h1 := upper (5222148550000000000) 105360907580539977006 (0.0522214855) (by norm_num) (by decide +kernel)
  have h2 := upper (-208790008000000000000) 12394714180804557250 (-2.0879000800) (by norm_num) (by decide +kernel)
  have h3 := upper (-188572812400000000000) 15171854928478926806 (-1.8857281240) (by norm_num) (by decide +kernel)
  have h4 := lower (-1447465876200000000000) 51729177392818 (-14.474658762) (by norm_num) (by decide +kernel)
  norm_num [total, fee, corner, edge] at h0 h1 h2 h3 h4 ⊢
  linarith only [h0, h1, h2, h3, h4]

end Page.Affine.Cubature

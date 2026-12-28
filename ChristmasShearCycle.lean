module

public import ChristmasShearWide
public import ChristmasShearData
public import ChristmasShearCoeff
public import ChristmasAffBernstein
public import ChristmasAffFaces

@[expose] public section


/-! Average each translated comparison over the three choices of distinguished
coordinate and collect the resulting scalar coefficients. -/
open Finset Real
noncomputable section
namespace Page.Affine.Cubature

def primary (u v : ℝ) : ℝ := 0.9999854*u + 0.00005*v
def secondary (u v : ℝ) : ℝ := 0.000025*u + 1.0000104*v

def channel (x : Rates) (c : Col) (u v : ℝ) :=
  Real.exp (u*x c + v*((∑ j, x j) - x c))

def tap (x : Rates) (j : Col) : ℝ :=
  0.9999854*x j + 0.000025*((∑ k, x k) - x j)

def w (x : Rates) (a b : ℝ) (i : Col) : Rates :=
  fun j => tap x j + if j=i then a+0.075 else b

def sample (x : Rates) (a b : ℝ) (i : Col) : Rates :=
  ![w x a b i i - 0.075, w x a b i (i+1), w x a b i (i+2)]

private theorem w_sum (x : Rates) (a b : ℝ) (i : Col) :
    ∑ j, w x a b i j = 1.0000354 * (∑ j, x j) + a+0.075+2*b := by
  fin_cases i <;> norm_num [w,tap,Fin.sum_univ_three] <;> ring

private theorem channel_w (x : Rates) (a b : ℝ) (i c : Col) (u v : ℝ) :
    channel (w x a b i) c u v =
      (if c=i then Real.exp (corner a b u v) else Real.exp (edge a b u v)) *
       channel x c (primary u v) (secondary u v) := by
  unfold channel
  rw [w_sum]
  simp only [w,tap,corner,edge,primary,secondary]
  split <;> rw [← Real.exp_add] <;> congr 1 <;> ring

theorem channel_sum (x : Rates) (a b : ℝ) (c : Col) (u v : ℝ) :
    ∑ i, channel (w x a b i) c u v =
    3 * fee a b u v * channel x c (primary u v) (secondary u v) := by
  simp only [channel_w, ← sum_mul]
  congr 1
  fin_cases c <;> norm_num [fee,Fin.sum_univ_three] <;> ring

private theorem shifted_sample (x : Rates) (a b : ℝ) (i j : Col) :
    shifted (sample x a b i) j = w x a b i (i+j) := by
  fin_cases j <;> simp [shifted,sample]

private theorem shifted_sum (x : Rates) (a b : ℝ) (i : Col) :
    ∑ j, shifted (sample x a b i) j = ∑ j, w x a b i j := by
  simp only [shifted_sample]
  exact Equiv.sum_comp (Equiv.addLeft i) _

private theorem sample_box {x : Rates} (hx : ∀ i, |x i| ≤ 500)
    {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (i j : Col) :
    |sample x a b i j| ≤ 510 := by
  have ht (k : Col) : |tap x k| ≤ 501 := by
    unfold tap
    rw [Fin.sum_univ_three]
    obtain ⟨h0,h0'⟩ := abs_le.mp (hx 0)
    obtain ⟨h1,h1'⟩ := abs_le.mp (hx 1)
    obtain ⟨h2,h2'⟩ := abs_le.mp (hx 2)
    obtain ⟨hk,hk'⟩ := abs_le.mp (hx k)
    rw [abs_le]
    constructor <;> linarith
  have hw (k : Col) : |w x a b i k| ≤ 505 := by
    obtain ⟨h0,h0'⟩ := abs_le.mp (ht k)
    obtain ⟨h1,h1'⟩ := abs_le.mp ha
    obtain ⟨h2,h2'⟩ := abs_le.mp hb
    unfold w
    split <;> rw [abs_le] <;> constructor <;> linarith
  fin_cases j
  · change |w x a b i i - 0.075| ≤ 510
    obtain ⟨lo, hi⟩ := abs_le.mp (hw i)
    rw [abs_le]
    constructor <;> linarith
  · exact (hw (i+1)).trans (by norm_num)
  · exact (hw (i+2)).trans (by norm_num)

private theorem copy_bound {x : Rates} (hx : ∀ i, |x i| ≤ 500)
    {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (i c : Col) :
    Q (sample x a b i 0) (sample x a b i 1) (sample x a b i 2) ≤
      channel (w x a b i) c 1 0.292 +
        ∑ j, (0.0000395 * channel (w x a b i) j (-0.300) 0 +
          0.0000005 * channel (w x a b i) j (-0.300) 0.785) := by
  have h := Widened.wide (bernstein faces) _ (sample_box hx ha hb i) (c-i)
  have extra (j : Col) :
      extraValue (sample x a b i) j =
        0.0000395 * channel (w x a b i) (i+j) (-0.300) 0 +
        0.0000005 * channel (w x a b i) (i+j) (-0.300) 0.785 := by
    unfold extraValue channel
    rw [shifted_sum,shifted_sample,zero_mul,add_zero]
  apply h.le.trans
  apply le_of_eq
  congr 1
  · unfold activeValue channel
    rw [shifted_sum,shifted_sample,add_sub_cancel,one_mul]
  · simp only [extra]
    exact Equiv.sum_comp (Equiv.addLeft i)
      (fun j => 0.0000395 * channel (w x a b i) j (-0.300) 0 +
        0.0000005 * channel (w x a b i) j (-0.300) 0.785)

private theorem cycle_average (x : Rates) (a b : ℝ) :
    shearCycle a b (x 0) (x 1) (x 2) =
      (∑ i, Q (sample x a b i 0) (sample x a b i 1) (sample x a b i 2))/3 := by
  have h0 : tap x 0 = skew (x 0) (x 1) (x 2) := by
    unfold tap skew; rw [Fin.sum_univ_three]; ring
  have h1 : tap x 1 = skew (x 1) (x 2) (x 0) := by
    unfold tap skew; rw [Fin.sum_univ_three]; ring
  have h2 : tap x 2 = skew (x 2) (x 0) (x 1) := by
    unfold tap skew; rw [Fin.sum_univ_three]; ring
  have co (i : Col) : sample x a b i 0 = tap x i + a := by
    change w x a b i i - 0.075 = _
    rw [w,ite_eq_left rfl]; ring
  have ca (i : Col) : sample x a b i 1 = tap x (i+1) + b := by
    change w x a b i (i+1) = _
    rw [w,ite_eq_right (show i+1 ≠ i by fin_cases i <;> decide)]
  have cb (i : Col) : sample x a b i 2 = tap x (i+2) + b := by
    change w x a b i (i+2) = _
    rw [w,ite_eq_right (show i+2 ≠ i by fin_cases i <;> decide)]
  rw [Fin.sum_univ_three]
  simp only [shearCycle, shearCopy, co, ca, cb, ←h0, ←h1, ←h2]
  rfl

theorem cycle_bound {x : Rates} (hx : ∀ i, |x i| ≤ 500)
    {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (c : Col) :
    shearCycle a b (x 0) (x 1) (x 2) ≤
      fee a b 1 0.292 * channel x c (primary 1 0.292) (secondary 1 0.292) +
      ∑ j, (0.0000395 * fee a b (-0.300) 0 *
        channel x j (primary (-0.300) 0) (secondary (-0.300) 0) +
        0.0000005 * fee a b (-0.300) 0.785 *
        channel x j (primary (-0.300) 0.785) (secondary (-0.300) 0.785)) := by
  rw [cycle_average]
  apply le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun i _ => copy_bound hx ha hb i c)) (by norm_num))
  rw [sum_add_distrib,channel_sum,sum_comm,add_div]
  apply le_of_eq
  congr 1
  · ring
  · rw [div_eq_mul_inv,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_add_distrib,←mul_sum,←mul_sum,channel_sum,channel_sum]
    ring

end Page.Affine.Cubature

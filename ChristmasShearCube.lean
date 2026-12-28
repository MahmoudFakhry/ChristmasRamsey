module

public import ChristmasShearCycle

@[expose] public section


/-! The reversed-shear comparison on the full domain of the graph inequality. -/
open Finset Real
noncomputable section
namespace Page.Affine
open Cubature

theorem shear_cube : ∀ x : Rates, (∀ i, |x i| ≤ 500) → ∀ c : Col,
    shearQ (x 0) (x 1) (x 2) ≤ shearMain x c + ∑ i, shearExtra x i := by
  intro x hx c
  have h₁ := cycle_bound hx (a := -0.0154115) (b := 0.0112258) (by norm_num) (by norm_num) c
  have h₂ := cycle_bound hx (a := -1.4886664) (b := -1.6) (by norm_num) (by norm_num) c
  have hm := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 0.9988))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 0.0012))
  unfold shearQ
  apply hm.trans
  rw [mul_add,mul_add,add_add_add_comm,mul_sum,mul_sum,←sum_add_distrib]
  apply add_le_add
  · calc
      _ = 1 * total 1 0.292 * channel x c (primary 1 0.292) (secondary 1 0.292) := by
        unfold total
        ring
      _ ≤ Real.exp 0.0423480730 * channel x c (primary 1 0.292) (secondary 1 0.292) :=
        mul_le_mul_of_nonneg_right main_cost (Real.exp_pos _).le
      _ = shearMain x c := by
        unfold channel shearMain primary secondary
        rw [← Real.exp_add]
        congr 1
        ring
  · refine sum_le_sum (fun i _ => ?_)
    unfold shearExtra
    rw [mul_add,mul_add,add_add_add_comm]
    apply add_le_add
    · calc
        _ = 0.0000395 * total (-0.300) 0 *
            channel x i (primary (-0.300) 0) (secondary (-0.300) 0) := by
          unfold total
          ring
        _ ≤ Real.exp (-10.146671016) *
            channel x i (primary (-0.300) 0) (secondary (-0.300) 0) :=
          mul_le_mul_of_nonneg_right low_cost (Real.exp_pos _).le
        _ = _ := by
          unfold channel primary secondary
          rw [← Real.exp_add]
          congr 1
          ring
    · calc
        _ = 0.0000005 * total (-0.300) 0.785 *
            channel x i (primary (-0.300) 0.785) (secondary (-0.300) 0.785) := by
          unfold total
          ring
        _ ≤ Real.exp (-14.474658762) *
            channel x i (primary (-0.300) 0.785) (secondary (-0.300) 0.785) :=
          mul_le_mul_of_nonneg_right high_cost (Real.exp_pos _).le
        _ = _ := by
          unfold channel primary secondary
          rw [← Real.exp_add]
          congr 1
          ring

end Page.Affine

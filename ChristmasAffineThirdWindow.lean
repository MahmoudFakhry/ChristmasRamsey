module

public import ChristmasAffineCubic

@[expose] public section


/-! Pass to ordered coordinates, certify the three-column comparison and
undo the relabeling. The same anchor coefficient is used at each color. -/
open Finset Real
noncomputable section
namespace Page.Affine

private theorem thirdOrder (x : Rates) :
    ∃ σ : Equiv.Perm Col, x (σ 1) ≤ x (σ 0) ∧ x (σ 2) ≤ x (σ 1) := by
  obtain ⟨a, _, hmax⟩ := univ.exists_max_image x univ_nonempty
  let τ := Equiv.swap 0 a
  have ht : ∀ c, x (τ c) ≤ x (τ 0) := by
    intro c
    rw [show τ 0 = a from Equiv.swap_apply_left 0 a]
    exact hmax _ (mem_univ _)
  rcases le_total (x (τ 2)) (x (τ 1)) with h | h
  · exact ⟨τ, ht 1, h⟩
  · refine ⟨(Equiv.swap 1 2).trans τ, ?_⟩
    have h0 : Equiv.swap (1 : Col) 2 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h0]
      using And.intro (ht 2) h

theorem third_sound (mixRule : MixClaim) (transfer : Transfer)
    (permutation : PermutationClaim) (standard : Standard)
    (polynomial : PolynomialCertificate)
    (shear_cube : ∀ x : Rates, (∀ i, |x i| ≤ 500) → ∀ c : Col,
      shearQ (x 0) (x 1) (x 2) ≤ shearMain x c + ∑ i, shearExtra x i)
    (s : Data) (fixed : ∀ c, realBook s 0 c = 0.9767868385)
    (pr : PriceCertificate s) (ext : Extension) : Works s 4467 0 := by
  intro p hp
  obtain ⟨σ,h₁,h₂⟩ := thirdOrder p
  have hs : p (σ 0)+p (σ 1)+p (σ 2) = 1 := by
    simpa only [Fin.sum_univ_three] using (Equiv.sum_comp σ p).trans hp.2.1
  have hmax : p (σ 0) ≤ upper := by
    exact (hp.2.2 _).trans ((fixed (σ 0)) ▸ pr.bound.le)
  have hordered : OrderedRegion (p ∘ σ) := by
    refine ⟨hmax,h₂,h₁,?_,hs⟩
    change 0.24 < p (σ 2)
    unfold upper at hmax
    linarith only [hs,hmax,h₁]
  obtain ⟨i, hf⟩ := ext _ hordered
  let b := (patches i).ctrl
  obtain ⟨ha,ht,hb⟩ := mixRule s 4467 0 b le_rfl (pr.mixtures i)
  apply permutation _ _ _ _ σ (fun c => (fixed (σ c)).trans (fixed c).symm)
  change fee3 b (p ∘ σ) + allowance < qConst at hf
  by_cases h : b.prev = 0
  · rw [fee3, if_pos h] at hf
    have ok := tri_approved polynomial hordered ha ht (pr.small i) hf
    exact transfer (triTest b (p ∘ σ)) _ _ _ _ ht (fun _ => le_rfl) ok.matchPrice hb
      (standard _ ok)
  · rw [fee3, if_neg h] at hf
    have hf' : shearFee b (p ∘ σ) + allowance < shearConst := by linarith only [hf]
    have ok := Sheared.tri_approved shear_cube hordered ha ht (pr.small i) hf'
    exact transfer (Sheared.triTest b (p ∘ σ)) _ _ _ _ ht (fun _ => le_rfl) ok.matchPrice hb
      (standard _ ok)

#print axioms third_sound

end Page.Affine

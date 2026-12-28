module

public import ChristmasExtraData
public import ChristmasShearCube
public import ChristmasAffineProfiles
public import ChristmasAffineThirdWindow
public import ChristmasAffineConclusion
public import AffineMix
public import ChristmasAffineTransfer
public import AffineLinearProof
public import ChristmasAffineFirstData
public import ChristmasAffineDenseData
public import AffineDiv
public import AffineFee
public import AffineBands
public import ChristmasAffinePairData
public import ChristmasAffinePatches
public import ChristmasAffineConvex
public import ChristmasAffinePrices
public import ChristmasPageUniversal
public import ChristmasTwinProof
public import AffGeometry
public import ChristmasAffBernstein

@[expose] public section


/-! The ranges partition the compact table into one distinguished row,
the original and inserted single-column rows and 815 two-column rows. All refer to the full
table regardless of their indices. -/
namespace Page.Affine

theorem single_windows : ∀ i : ℕ, 1 ≤ i → i ≤ 1237 → Works data 4467 i := by
  intro i hlo hhi
  exact first_sound mix_sound linear_offer window_transfer Checked.div_sound
    data 4467 i (first_records i hlo hhi)

theorem double_windows : ∀ i : ℕ, 1238 ≤ i → i ≤ 1588 → Works data 4467 i := by
  intro i hlo hhi
  exact pair_sound mix_sound window_transfer permute_window (fee_sound Checked.div_sound)
    pair_comparison Twin.shapes entropy_shape data 4467 i (pair_records i hlo hhi)

theorem triple_window (cert : FacesClaim) : Works data 4467 0 :=
  third_sound mix_sound window_transfer permute_window standard_comparison
    ⟨geometry (bernstein cert),poly_growth,poly_positive⟩ shear_cube data anchor prices
    (extend data entropy_shape mix_sound prices patch_cover)

theorem all_windows (cert : FacesClaim) : ∀ i < 4467, Works data 4467 i := by
  intro i hi
  by_cases h : i = 0
  · subst i
    exact triple_window cert
  rcases le_or_gt i 1237 with hs | hd
  · exact single_windows i (by omega) hs
  rcases le_or_gt i 1588 with hp | he
  · exact double_windows i (by omega) hp
  rcases lt_or_ge i 4003 with ha | ha
  · exact first_sound mix_sound linear_offer window_transfer Checked.div_sound
      data 4467 i (dense_records i he ha)
  · exact pair_sound mix_sound window_transfer permute_window (fee_sound Checked.div_sound)
      pair_comparison Twin.shapes entropy_shape data 4467 i (extra_records i ha hi)

theorem all_planes (cert : FacesClaim) :
    ∀ i < 4467, Plane (realBook data i) :=
  close cover (realBook data) 4467 (by decide) positive (all_windows cert)

end Page.Affine

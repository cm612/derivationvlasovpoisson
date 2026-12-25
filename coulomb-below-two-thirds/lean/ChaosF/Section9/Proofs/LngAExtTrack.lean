module

public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Section9.Proofs.LngBRegular
public import ChaosF.Section9.Proofs.LngBStrong
public import ChaosF.Section9.Proofs.LngALocal
public import ChaosF.Section3.Proofs.RegSystemVirial

/-! # Reference tracking outside a fixed long-history prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

lemma lngA_ext_entry_le {N : ℕ} (D : Block N) (H : Entries N) (hH : IsHistory D H)
    {n : ℕ} {t u : ℝ} (ht : Current D H n t) (hu : u ∈ Icc 0 t)
    (j : Fin N) (hj : j ∉ before D H n) : u ≤ entry D H j := by
  by_contra! he
  obtain ⟨v, hv₁, hv₂⟩ := exists_between he
  have htf : 0 ≤ D.tf := ht.2.1.trans ht.2.2.1
  have hvr : v ∈ Icc 0 D.tf :=
    ⟨(lngA_entry_nonneg D htf H hH.range j).trans hv₁.le, hv₂.le.trans (hu.2.trans ht.2.2.1)⟩
  have hjv : j ∈ cur D H v := (lngB_mem_cur D H j hvr).mpr hv₁.le
  exact hj (lngB_cur_subset D H hH ht (hv₂.trans_le hu.2) hjv)

theorem lngA_ext_track (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Current D H n t →
        ∀ u ∈ Icc 0 t, ∀ j ∉ before D H n,
          ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j := by
  obtain ⟨m₁, κ₀, hk, hreg⟩ :=
    lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hk, fun P hP => ?_⟩
  obtain ⟨_, _, N₀, h⟩ := hreg P hP
  refine ⟨N₀, ?_⟩
  intro f N hN₀ hN D hDζ hReady H hH n t ht u hu j hj
  have hur : u ∈ Icc 0 D.tf := Icc_subset_Icc_right ht.2.2.1 hu
  exact (h f N hN₀ hN D hDζ hReady H hH u hur j
    (lngA_ext_entry_le D H hH ht hu j hj)).2.1

end ChaosF.Proofs

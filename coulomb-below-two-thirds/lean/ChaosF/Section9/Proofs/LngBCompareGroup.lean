module

public import ChaosF.Section9.Proofs.OmiBounded
public import ChaosF.Section9.Proofs.LngBExterior

/-! # Long comparison work within one bounded launch group -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

private lemma lngB_compare_shift_integral {N : ℕ} {D : Block N} {Z : ℝ → Config N}
    (hγ : D.γ = fun u => Z (D.t₀ + u)) (f : Config N → ℝ) :
    (∫ u in (0 : ℝ)..D.tf, f (D.γ u)) = ∫ u in D.t₀..D.t₀ + D.tf, f (Z u) := by
  rw [hγ]
  simpa only [add_zero] using intervalIntegral.integral_comp_add_left
    (a := (0 : ℝ)) (b := D.tf) (fun u => f (Z u)) D.t₀

theorem lngB_compare_group (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (T pad Cf cf : ℝ) (r : RunConst) (E : Env) (R : Run N) (Z : ℝ → Config N)
      (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → ∀ P : Pm,
      Ready P D T pad Cf cf E.f → D.tf ≤ 1 → ∀ H : Entries N, IsHistory D H →
      ∀ i, D.tf ≤ entry D H i → (grp D i).card ≤ m₀ →
      (∫ u in (0 : ℝ)..D.tf, ∑ j ∈ grp D i, ∑ l ∈ (grp D i).filter (fun l => j < l),
        Fω E (D.γ u) j l) ≤
        C * logScale N * (charge N / E.ε N + Real.sqrt (charge N / E.ε N) *
          (((grp D i).card : ℝ) * (sc xD N + P.Lc N * (D.tf + (N : ℝ) ^ (-10 : ℝ)))) +
          (charge N / E.ε N) * D.tf) := by
  obtain ⟨C, hC, N₀, hbounded⟩ := omi_bounded_set m₀
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN₀ hN T pad Cf cf r E R Z te g D ho P hR htf H hH i hentry hcard
  let B := grp D i
  let Fext := fun Y : Config N => ∑ j ∈ B,
    ‖charge N • ∑ l ∈ Finset.univ.filter (fun l => l ∉ B), E.K N ((Y j).1 - (Y l).1)‖
  let G := fun Y : Config N => ∑ j ∈ B, ∑ l ∈ B.filter (fun l => j < l), Fω E Y j l
  have hγ : D.γ = fun u => Z (D.t₀ + u) := by rw [ho.eq]; rfl
  have hζ : D.ζ = E.ζ := by rw [ho.eq]; rfl
  have hε : D.ε = E.ε N := by rw [ho.eq]; rfl
  have htf₀ := hR.physical.range.1
  have hle : D.t₀ ≤ D.t₀ + D.tf := le_add_of_nonneg_right htf₀
  have hlt : D.t₀ + D.tf ≤ D.t₀ + 1 := by linarith
  have hext := lngB_group_exterior hN D hR.physical P hR.force H hH i ⟨htf₀, le_rfl⟩ hentry
  unfold lngB_exterior at hext
  rw [hζ, hε] at hext
  change (∫ u in (0 : ℝ)..D.tf, Fext (D.γ u)) ≤ _ at hext
  rw [lngB_compare_shift_integral hγ Fext] at hext
  have hest := hbounded E ho.good.cut ho.good.beta N hN₀ hN Z ho.sol D.t₀ (D.t₀ + D.tf)
    hle hlt B hcard _ hext
  rw [add_sub_cancel_left] at hest
  change (∫ u in (0 : ℝ)..D.tf, G (D.γ u)) ≤ _
  rw [lngB_compare_shift_integral hγ G]
  exact hest

end ChaosF.Proofs

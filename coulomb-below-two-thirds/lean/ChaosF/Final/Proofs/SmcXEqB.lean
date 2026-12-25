module

public import ChaosF.Final.Proofs.SmcXEqA

/-! # Part F, flux correction (F8, helper B): exchangeability of the particle flow and the force identity
`E[<psi(Z_1(t)), F_1(Z(t))>] = (1 - N^-1) E[<psi(Z_1), coreForce(Z_1 - Z_2)>]` for the pair marginal. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

/-- A bounded measurable function is integrable under a finite measure. -/
lemma smx_e_int_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

lemma smx_e_flow_meas (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Measurable (General.flow (N := N) K t) :=
  (smx_flow_joint hK hN).comp (measurable_const.prodMk measurable_id)

/-- Exchangeability: the pair `(Z_1(t), Z_j(t))` has the pair law of `(Z_1(t), Z_2(t))`, for `j ≠ 1`, `j` not index `1`. -/
lemma smx_e_exch_pair (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (h : Phase × Phase → ℝ) (hh : Measurable h)
    (j : Fin N) (hj : j ≠ ⟨0, by omega⟩) :
    ∫ Z, h (General.flow K t Z ⟨0, by omega⟩, General.flow K t Z j) ∂(productLaw f 0 N) =
      ∫ Z, h (General.flow K t Z ⟨0, by omega⟩, General.flow K t Z ⟨1, by omega⟩) ∂(productLaw f 0 N) := by
  have hN1 : 1 ≤ N := by omega
  have hflow := smx_e_flow_meas β hK hN1 t
  set σ : Equiv.Perm (Fin N) := Equiv.swap (⟨1, by omega⟩ : Fin N) j with hσdef
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h'; simp [Fin.ext_iff] at h'
    · intro h'; apply hj; exact h'.symm
  have hσ1 : σ ⟨1, by omega⟩ = j := Equiv.swap_apply_left _ _
  have hperm : Measurable (fun Z : Config N => fun i => Z (σ i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (σ i))
  have hG1 : Measurable (fun Z : Config N => h (Z ⟨0, by omega⟩, Z j)) :=
    hh.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hG2 : Measurable (fun Z : Config N => h (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩)) :=
    hh.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hL : ∫ Z, h (General.flow K t Z ⟨0, by omega⟩, General.flow K t Z j) ∂(productLaw f 0 N)
      = ∫ Z, h (Z ⟨0, by omega⟩, Z j) ∂(General.particleLaw (N := N) K f t) := by
    unfold General.particleLaw
    rw [integral_map hflow.aemeasurable hG1.aestronglyMeasurable]
  have hR : ∫ Z, h (General.flow K t Z ⟨0, by omega⟩, General.flow K t Z ⟨1, by omega⟩)
      ∂(productLaw f 0 N)
      = ∫ Z, h (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩) ∂(General.particleLaw (N := N) K f t) := by
    unfold General.particleLaw
    rw [integral_map hflow.aemeasurable hG2.aestronglyMeasurable]
  rw [hL, hR]
  have hk := integral_map (μ := General.particleLaw (N := N) K f t) hperm.aemeasurable
    hG2.aestronglyMeasurable
  rw [smx_exch β hK hf hN1 t σ] at hk
  rw [hk]
  congr 1
  funext Z
  simp only [hσ0, hσ1]

/-- The force identity at a fixed time: with `psi` bounded measurable,
`E <psi(Z_1), F_1(Z)> = (1 - N^-1) * (pair-marginal integral of <psi(z_1), coreForce(x_1 - x_2)>)`. -/
lemma smx_e_force_pair (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (ψ : Phase → Pos) (hψm : Measurable ψ)
    (B : ℝ) (hψB : ∀ z, ‖ψ z‖ ≤ B) :
    ∫ Z, inner ℝ (ψ (General.flow K t Z ⟨0, by omega⟩))
        (CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, by omega⟩) ∂(productLaw f 0 N) =
      (1 - (N : ℝ)⁻¹) * ∫ w, inner ℝ (ψ w.1)
        (K (w.1.1 - w.2.1)) ∂(General.pairMarginal (N := N) K f t (by omega)) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : 1 < N := by omega
  have hε : 0 < coreRadius β N := smx_hr β hN0
  set K := K with hKdef
  set h : Phase × Phase → ℝ := fun w => inner ℝ (ψ w.1) (K (w.1.1 - w.2.1)) with hhdef
  have hKm : Measurable K := smx_r_cf_meas hK
  have hh : Measurable h :=
    (hψm.comp measurable_fst).inner (hKm.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)))
  have hKb : ∀ x, ‖K x‖ ≤ CK / ε ^ 2 := fun x => smx_r_cf_bound hK x
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hψB 0)
  have hhb : ∀ w, ‖h w‖ ≤ B * (CK / ε ^ 2) := by
    intro w
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hψB _) (hKb _) (norm_nonneg _) hB0)
  haveI := tag_productLaw_prob hf N
  have hF : ∀ Y : Config N, inner ℝ (ψ (Y ⟨0, hN0⟩)) (CoulombCutoff.particleForce K Y ⟨0, hN0⟩) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N), h (Y ⟨0, hN0⟩, Y j) := by
    intro Y
    unfold CoulombCutoff.particleForce
    rw [inner_smul_right, inner_sum, Finset.mul_sum]
  have hint : ∀ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
      ∫ Z, h (General.flow K t Z ⟨0, hN0⟩, General.flow K t Z j) ∂(productLaw f 0 N) =
        ∫ w, h w ∂(General.pairMarginal (N := N) K f t (by omega)) := by
    intro j hj
    have hj' : j ≠ ⟨0, hN0⟩ := Finset.ne_of_mem_erase hj
    rw [smx_e_exch_pair β hK hf hN t h hh j hj', smx_e_pair_eq K f t hN1 (smx_e_flow_meas β hK hN1 t) hN2]
    have hpm : Measurable (fun Z : Config N => (General.flow K t Z ⟨0, hN0⟩,
        General.flow K t Z ⟨1, hN2⟩)) :=
      (((measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t))).prodMk
        (((measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t)))
    rw [integral_map hpm.aemeasurable hh.aestronglyMeasurable]
  have hintg : ∀ j : Fin N, Integrable (fun Z : Config N => h (General.flow K t Z ⟨0, hN0⟩,
      General.flow K t Z j)) (productLaw f 0 N) := by
    intro j
    refine smx_e_int_bdd ?_ _ (fun Z => hhb _)
    exact hh.comp (((measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t)).prodMk
      ((measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t)))
  have hcard : (Finset.univ.erase (⟨0, hN0⟩ : Fin N)).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  calc ∫ Z, inner ℝ (ψ (General.flow K t Z ⟨0, hN0⟩))
        (CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) ∂(productLaw f 0 N)
      = ∫ Z, (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
          h (General.flow K t Z ⟨0, hN0⟩, General.flow K t Z j) ∂(productLaw f 0 N) :=
        integral_congr_ae (ae_of_all _ fun Z => hF _)
    _ = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
          ∫ Z, h (General.flow K t Z ⟨0, hN0⟩, General.flow K t Z j) ∂(productLaw f 0 N) := by
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hintg j)]
    _ = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
          ∫ w, h w ∂(General.pairMarginal (N := N) K f t (by omega)) := by
        rw [Finset.sum_congr rfl hint]
    _ = (1 - (N : ℝ)⁻¹) * ∫ w, h w ∂(General.pairMarginal (N := N) K f t (by omega)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        have hNr : (N : ℝ) ≠ 0 := by positivity
        have hN1r : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN1]; simp
        rw [hN1r]
        field_simp

end ChaosF.Proofs.SmcX

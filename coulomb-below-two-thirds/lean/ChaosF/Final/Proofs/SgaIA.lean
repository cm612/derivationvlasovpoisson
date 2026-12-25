module

public import ChaosF.Final.Proofs.SgaRM
public import ChaosF.Section3.Proofs.CpCont
public import ChaosF.Section2.Proofs.VirialSoftened

/-! # Job S-A, A1 (prefix `sgi_`): the flux identity at a fixed time in particle form

* `sgi_perm_pair`: a permutation of `Fin N` sending `z ↦ a`, `o ↦ b` (for `z ≠ o`, `a ≠ b`).
* `sgi_exch_pair`: exchangeability of an arbitrary ordered pair of particles along the flow.
* `sgi_force_sum`: `E[ N^-1 sum_i <psi(Z_i), F_i> ] = (1 - N^-1) E_pair[<psi(z_1), K(z_1 - z_2)>]`.
* `sga_A1` (namespace `ChaosF`): the flux identity `sgaIsFlux` rewritten with `sgi_force_sum`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

/-- Helpers (copies of the `fe_*`/`flx_*`/`flr_*` lemmas, which are not importable next to `SgaDefs`). -/
lemma sgi_hr (β : ℝ) {N : ℕ} (hN : 0 < N) : 0 < coreRadius β N := by
  unfold coreRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma sgi_flow_meas (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Measurable (particleFlow (N := N) ζ β t) :=
  (tag_flow_meas ζ hζ β hN).comp (measurable_const.prodMk measurable_id)

lemma sgi_int_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

lemma sgi_pair_eq (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ}
    (hm : Measurable (particleFlow (N := N) ζ β t)) (hN1 : 1 < N) :
    pairMarginal (N := N) ζ β f t hN1 =
      (productLaw f 0 N).map (fun Z : Config N => (particleFlow ζ β t Z ⟨0, by omega⟩,
        particleFlow ζ β t Z ⟨1, hN1⟩)) := by
  unfold pairMarginal particleLaw
  rw [Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hm]
  rfl

lemma sgi_exch (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {f : ℝ → Phase → ℝ} {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (particleLaw (N := N) ζ β f t).map (fun Z i => Z (σ i)) = particleLaw (N := N) ζ β f t :=
  fin_exch (tag_flowKernel ζ hζ (sgi_hr β (by omega))) hN t σ

lemma sgi_cf_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) : Measurable (coreForce ζ ε) :=
  (ChaosF.Proofs.cp_core_continuous hζ hε).measurable

lemma sgi_cf_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 8 / ε ^ 2 := by
  refine (ChaosF.Proofs.coreForce_le_softened_proof ζ hζ hε x).trans ?_
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [norm_nonneg x]

/-- A permutation sending `z ↦ a` and `o ↦ b`, for `z ≠ o` and `a ≠ b`. -/
lemma sgi_perm_pair {N : ℕ} (z o a b : Fin N) (hzo : z ≠ o) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin N), σ z = a ∧ σ o = b := by
  set τ : Equiv.Perm (Fin N) := Equiv.swap z a with hτ
  have hc : τ b ≠ z := by
    intro h
    apply hab
    have h2 : τ (τ b) = τ z := congrArg τ h
    rw [Equiv.swap_apply_self] at h2
    rw [h2]
    exact (Equiv.swap_apply_left z a).symm
  refine ⟨τ * Equiv.swap o (τ b), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzo (Ne.symm hc)]
    exact Equiv.swap_apply_left z a
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- Exchangeability of an ordered pair of distinct particles along the flow. -/
lemma sgi_exch_pair (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (h : Phase × Phase → ℝ) (hh : Measurable h)
    (a b : Fin N) (hab : a ≠ b) :
    ∫ Z, h (particleFlow ζ β t Z a, particleFlow ζ β t Z b) ∂(productLaw f 0 N) =
      ∫ Z, h (particleFlow ζ β t Z ⟨0, by omega⟩, particleFlow ζ β t Z ⟨1, by omega⟩) ∂(productLaw f 0 N) := by
  have hN1 : 1 ≤ N := by omega
  have hflow := sgi_flow_meas ζ hζ β hN1 t
  have hzo : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    intro h'; simp [Fin.ext_iff] at h'
  obtain ⟨σ, hσa, hσb⟩ := sgi_perm_pair _ _ a b hzo hab
  have hperm : Measurable (fun Z : Config N => fun i => Z (σ i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (σ i))
  have hG1 : Measurable (fun Z : Config N => h (Z a, Z b)) :=
    hh.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hG2 : Measurable (fun Z : Config N => h (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩)) :=
    hh.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hL : ∫ Z, h (particleFlow ζ β t Z a, particleFlow ζ β t Z b) ∂(productLaw f 0 N)
      = ∫ Z, h (Z a, Z b) ∂(particleLaw (N := N) ζ β f t) := by
    unfold particleLaw
    rw [integral_map hflow.aemeasurable hG1.aestronglyMeasurable]
  have hR : ∫ Z, h (particleFlow ζ β t Z ⟨0, by omega⟩, particleFlow ζ β t Z ⟨1, by omega⟩)
      ∂(productLaw f 0 N)
      = ∫ Z, h (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩) ∂(particleLaw (N := N) ζ β f t) := by
    unfold particleLaw
    rw [integral_map hflow.aemeasurable hG2.aestronglyMeasurable]
  rw [hL, hR]
  have hk := integral_map (μ := particleLaw (N := N) ζ β f t) hperm.aemeasurable
    hG2.aestronglyMeasurable
  rw [sgi_exch ζ hζ β hN1 t σ] at hk
  rw [hk]
  congr 1
  funext Z
  simp only [hσa, hσb]

/-- The force sum in pair form: `E[N^-1 sum_i <psi(Z_i), F_i>] = (1 - N^-1) * pair-marginal integral`. -/
lemma sgi_force_sum (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (ψ : Phase → Pos) (hψm : Measurable ψ)
    (B : ℝ) (hψB : ∀ z, ‖ψ z‖ ≤ B) :
    ∫ Z, (N : ℝ)⁻¹ * ∑ i, inner ℝ (ψ (particleFlow ζ β t Z i)) (newtonForce ζ β (particleFlow ζ β t Z) i)
        ∂(productLaw f 0 N) =
      (1 - (N : ℝ)⁻¹) * ∫ w, inner ℝ (ψ w.1)
        (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1)) ∂(pairMarginal (N := N) ζ β f t (by omega)) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : 1 < N := by omega
  have hε : 0 < coreRadius β N := sgi_hr β hN0
  set K := coreForce ζ (coreRadius β N) with hKdef
  set h : Phase × Phase → ℝ := fun w => inner ℝ (ψ w.1) (K (w.1.1 - w.2.1)) with hhdef
  have hKm : Measurable K := sgi_cf_meas hζ hε
  have hh : Measurable h :=
    (hψm.comp measurable_fst).inner (hKm.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)))
  have hKb : ∀ x, ‖K x‖ ≤ 8 / coreRadius β N ^ 2 := fun x => sgi_cf_bound hζ hε x
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hψB 0)
  have hhb : ∀ w, ‖h w‖ ≤ B * (8 / coreRadius β N ^ 2) := by
    intro w
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hψB _) (hKb _) (norm_nonneg _) hB0)
  haveI := tag_productLaw_prob hf N
  have hF : ∀ (Y : Config N) (i : Fin N), inner ℝ (ψ (Y i)) (newtonForce ζ β Y i) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, h (Y i, Y j) := by
    intro Y i
    unfold newtonForce CoulombCutoff.particleForce
    rw [inner_smul_right, inner_sum, Finset.mul_sum]
  have hint : ∀ i j : Fin N, i ≠ j →
      ∫ Z, h (particleFlow ζ β t Z i, particleFlow ζ β t Z j) ∂(productLaw f 0 N) =
        ∫ w, h w ∂(pairMarginal (N := N) ζ β f t (by omega)) := by
    intro i j hij
    rw [sgi_exch_pair ζ hζ β hf hN t h hh i j hij,
      sgi_pair_eq ζ β f t (sgi_flow_meas ζ hζ β hN1 t) hN2]
    have hpm : Measurable (fun Z : Config N => (particleFlow ζ β t Z ⟨0, by omega⟩,
        particleFlow ζ β t Z ⟨1, hN2⟩)) :=
      (((measurable_pi_apply _).comp (sgi_flow_meas ζ hζ β hN1 t))).prodMk
        (((measurable_pi_apply _).comp (sgi_flow_meas ζ hζ β hN1 t)))
    rw [integral_map hpm.aemeasurable hh.aestronglyMeasurable]
  have hintg : ∀ i j : Fin N, Integrable (fun Z : Config N =>
      h (particleFlow ζ β t Z i, particleFlow ζ β t Z j)) (productLaw f 0 N) := by
    intro i j
    refine sgi_int_bdd ?_ _ (fun Z => hhb _)
    exact hh.comp (((measurable_pi_apply _).comp (sgi_flow_meas ζ hζ β hN1 t)).prodMk
      ((measurable_pi_apply _).comp (sgi_flow_meas ζ hζ β hN1 t)))
  have hpt : ∀ Z : Config N, (N : ℝ)⁻¹ * ∑ i, inner ℝ (ψ (particleFlow ζ β t Z i))
      (newtonForce ζ β (particleFlow ζ β t Z) i) =
      (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        h (particleFlow ζ β t Z i, particleFlow ζ β t Z j) := fun Z => by
    rw [Finset.sum_congr rfl (fun i _ => hF (particleFlow ζ β t Z) i)]
  calc ∫ Z, (N : ℝ)⁻¹ * ∑ i, inner ℝ (ψ (particleFlow ζ β t Z i))
        (newtonForce ζ β (particleFlow ζ β t Z) i) ∂(productLaw f 0 N)
      = ∫ Z, (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          h (particleFlow ζ β t Z i, particleFlow ζ β t Z j) ∂(productLaw f 0 N) :=
        integral_congr_ae (ae_of_all _ fun Z => hpt Z)
    _ = (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          ∫ Z, h (particleFlow ζ β t Z i, particleFlow ζ β t Z j) ∂(productLaw f 0 N) := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
          (integrable_finsetSum (Finset.univ.erase i) (fun j _ => hintg i j)).const_mul _)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hintg i j)]
    _ = (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          ∫ w, h w ∂(pairMarginal (N := N) ζ β f t (by omega)) := by
        refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j hj => ?_))
        exact hint i j (Finset.ne_of_mem_erase hj).symm
    _ = (1 - (N : ℝ)⁻¹) * ∫ w, h w ∂(pairMarginal (N := N) ζ β f t (by omega)) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub hN1]
        have hNr : (N : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp

end ChaosF.Proofs

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- A1 (flux identity at a fixed time, particle form): `int <psi, J_u> = E[ N^-1 sum_i <psi(Z_i(u)), F_i(u)> ]
- int <psi, E_N> dg_u`, from the defining identity `sgaIsFlux` and `sgi_force_sum`. -/
theorem sga_A1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos)
    (hJ : sgaIsFlux ζ β T f N hN J) (u : ℝ) (hu : u ∈ Icc 0 T)
    (ψ : Phase → Pos) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ z, ‖ψ z‖ ≤ B) :
    ∫ z, inner ℝ (ψ z) (J u z) =
      (∫ Z₀, (N : ℝ)⁻¹ * ∑ i, inner ℝ (ψ (particleFlow ζ β u Z₀ i)) (newtonForce ζ β (particleFlow ζ β u Z₀) i)
          ∂(productLaw f 0 N)) -
        ∫ z, inner ℝ (ψ z) (fluxField (N := N) ζ β f u (by omega) z.1)
          ∂(firstMarginal (N := N) ζ β f u (by omega)) := by
  unfold sgaIsFlux at hJ
  rw [(hJ u hu).2.2 ψ hψ ⟨B, hB⟩, ChaosF.Proofs.sgi_force_sum ζ hζ β hf hN u ψ hψ B hB]

end ChaosF

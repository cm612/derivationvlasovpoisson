module

public import VPFPChaos.Infra.Entropy.Gibbs
public import VPFPChaos.Infra.ODE.Measurability
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Logic.Equiv.Fintype

/-! Uniform transfer of small expectations under a finite entropy bound. -/

@[expose] public section

namespace VPFPChaos

open MeasureTheory InformationTheory ProbabilityTheory CoulombCutoff
open scoped NNReal ENNReal

/-- A bound on total relative entropy gives a uniform modulus of
transfer for expectations of measurable tests with values in `[0,1]`. -/
theorem transfer_small {α : Type*} [MeasurableSpace α] (H0 : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], klDiv μ ν ≤ ENNReal.ofReal H0 →
      ∀ W : α → ℝ, Measurable W → (∀ x, 0 ≤ W x) → (∀ x, W x ≤ 1) → ∫ x, W x ∂ν ≤ δ → ∫ x, W x ∂μ ≤ ε := by
  let A := (max H0 0 + Real.log 2) / ε + 1
  refine ⟨Real.exp (-A), Real.exp_pos _, ?_⟩
  intro μ ν _ _ hkl W hW h0 h1 hm
  have hfin : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  let m : ℝ := ∫ x, W x ∂ν
  have hm0 : 0 ≤ m := integral_nonneg h0
  rcases hm0.eq_or_lt with hz | hp
  · rw [integral_eq_zero_of_transfer_zero hW h0 h1 hfin hz.symm]
    exact hε.le
  · have hA : 0 < A := by
      dsimp only [A]
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hm' : m ≤ (Real.exp A)⁻¹ := by
      rw [← Real.exp_neg]
      exact hm
    have he : Real.exp A ≤ 1 / m := by
      rw [le_div_iff₀ hp]
      calc
        _ ≤ Real.exp A * (Real.exp A)⁻¹ := mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos A).ne'
    have hlog : A ≤ Real.log (1 + 1 / m) := by
      rw [← Real.log_exp A]
      exact Real.log_le_log (Real.exp_pos A) (by linarith)
    have hto : (klDiv μ ν).toReal ≤ max H0 0 := by
      simpa only [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    have hAe : A * ε = max H0 0 + Real.log 2 + ε := by
      dsimp only [A]
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    refine (transfer_le hW h0 h1 hfin hp).trans ?_
    apply (div_le_iff₀ (hA.trans_le hlog)).2
    have hprod := mul_le_mul_of_nonneg_right hlog hε.le
    linarith only [hto, hAe, hprod, hε]

/-- Passing both initial laws through the same independent Wiener
noise and path map cannot increase relative entropy. -/
theorem particle_klDiv_le (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ ν : Measure (Config N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    klDiv (particleLaw I T μ W) (particleLaw I T ν W) ≤ klDiv μ ν := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let νW := Measure.pi fun _ : Fin N => W
  let F := fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T p.1 p.2
  have hμ : AEMeasurable F (μ.prod νW) := pathMap_aemeasurable_of I T μ W hW
  have hν : AEMeasurable F (ν.prod νW) := pathMap_aemeasurable_of I T ν W hW
  have h := hμ.add_measure hν
  let F' := h.mk F
  have hF' : Measurable F' := h.measurable_mk
  have hh : F =ᵐ[μ.prod νW] F' ∧ F =ᵐ[ν.prod νW] F' :=
    ae_add_measure_iff.mp h.ae_eq_mk
  change klDiv ((μ.prod νW).map F) ((ν.prod νW).map F) ≤ _
  rw [Measure.map_congr hh.1, Measure.map_congr hh.2]
  refine (klDiv_map_le _ _ hF').trans_eq ?_
  simpa only [Measure.compProd_const] using
    klDiv_compProd_left μ ν (Kernel.const (Config N) νW)

/-- Relabelling commutes with the force even for configurations at
which the totalized kernel takes its arbitrary singular-set values. -/
private theorem w2_force_perm (I : Interaction) {N : ℕ} (π : Equiv.Perm (Fin N))
    (z : Config N) (i : Fin N) :
    force I N (fun j => z (π j)) i = force I N z (π i) := by
  classical
  let g := fun j : Fin N => I.K ((z (π i)).1 - (z j).1)
  have hl := Finset.sum_erase_add Finset.univ (fun j => g (π j)) (Finset.mem_univ i)
  have hr := Finset.sum_erase_add Finset.univ g (Finset.mem_univ (π i))
  have hfull : ∑ j, g (π j) = ∑ j, g j := Equiv.sum_comp π g
  exact congrArg (fun w : Pos => ((N : ℝ)⁻¹) • w)
    (add_right_cancel (hl.trans (hfull.trans hr.symm)))

/-- Relabelling positions, velocities and driving paths preserves the
pathwise integral equations and the collision-free property. -/
private theorem w2_particleSol_perm {I : Interaction} {N : ℕ} {z : Config N}
    {w : Fin N → C(ℝ≥0, Pos)} {T : ℝ≥0} {Z : ℝ → Config N}
    (h : IsParticleSol I w z T Z) (π : Equiv.Perm (Fin N)) :
    IsParticleSol I (fun j => w (π j)) (fun j => z (π j)) T (fun t j => Z t (π j)) := by
  refine ⟨continuousOn_pi.mpr (fun i => continuousOn_pi.mp h.continuousOn (π i)),
    congrArg (fun z' : Config N => fun i => z' (π i)) h.start,
    ?_, ?_, fun i t ht => h.position (π i) t ht, ?_⟩
  · intro t ht i j hij
    exact h.mem_collisionFree t ht (π i) (π j) (fun he => hij (π.injective he))
  · intro i
    simpa only [w2_force_perm] using h.intervalIntegrable_force (π i)
  · intro i t ht
    simpa only [w2_force_perm] using h.velocity (π i) t ht

/-- The lifetime cannot decrease under a relabelling. -/
private theorem w2_lifetime_perm_le (I : Interaction) {N : ℕ} (π : Equiv.Perm (Fin N))
    (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    lifetime I w z ≤ lifetime I (fun j => w (π j)) (fun j => z (π j)) := by
  unfold lifetime
  refine iSup_le fun T => iSup_le fun ⟨Z, hZ⟩ => ?_
  exact le_iSup_of_le T (le_iSup_of_le ⟨_,w2_particleSol_perm hZ π⟩ le_rfl)

/-- The particle paths, including the cemetery value, commute with
relabeling at the sample level. -/
private theorem w2_pathMap_perm (I : Interaction) (T : ℝ≥0) {N : ℕ}
    (π : Equiv.Perm (Fin N)) (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    pathMap I T (fun j => z (π j)) (fun j => w (π j)) =
      fun i => pathMap I T z w (π i) := by
  have hl : lifetime I (fun j => w (π j)) (fun j => z (π j)) = lifetime I w z := by
    apply le_antisymm _ (w2_lifetime_perm_le I π z w)
    simpa using w2_lifetime_perm_le I π.symm (fun j => z (π j)) (fun j => w (π j))
  by_cases h : (T : ℝ≥0∞) < lifetime I w z
  · have h' : (T : ℝ≥0∞) < lifetime I (fun j => w (π j)) (fun j => z (π j)) := by rwa [hl]
    have hz := isParticleSol_unique I (solOf_spec I h') (w2_particleSol_perm (solOf_spec I h) π)
    funext i
    unfold pathMap
    rw [dite_eq_left h', dite_eq_left h]
    apply congrArg Sum.inl
    apply ContinuousMap.ext
    intro t
    exact congrFun (hz t t.2) i
  · have h' : lifetime I (fun j => w (π j)) (fun j => z (π j)) ≤ (T : ℝ≥0∞) :=
      hl.le.trans (le_of_not_gt h)
    rw [pathMap_of_le I h', pathMap_of_le I (le_of_not_gt h)]

/-- The path law of an exchangeable initial configuration remains
exchangeable when the driving noises are independent and identically distributed. -/
theorem particleLaw_symmetric (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ] (hμ : IsSymmetric μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (σ : Equiv.Perm (Fin N)) :
    (particleLaw I T μ W).map (fun ω : Fin N → CemPath T => fun i => ω (σ i)) = particleLaw I T μ W := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let νW := Measure.pi fun _ : Fin N => W
  let Rz := fun z : Config N => fun i => z (σ i)
  let Rw := fun w : Fin N → C(ℝ≥0, Pos) => fun i => w (σ i)
  let Rp := fun p : Fin N → CemPath T => fun i => p (σ i)
  let F := fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T p.1 p.2
  have hz : Measurable Rz := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hw : Measurable Rw := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hp : Measurable Rp := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hF : AEMeasurable F (μ.prod νW) := pathMap_aemeasurable_of I T μ W hW
  have hm : νW.map Rw = νW := by
    have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => C(ℝ≥0, Pos)) σ.symm :
        (Fin N → C(ℝ≥0, Pos)) → (Fin N → C(ℝ≥0, Pos))) = Rw := by
      funext w i
      simpa [Rw] using
        (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => C(ℝ≥0, Pos)) w (σ i))
    rw [← he]
    exact Measure.pi_map_piCongrLeft σ.symm (fun _ => W)
  have hprod : (μ.prod νW).map (Prod.map Rz Rw) = μ.prod νW := by
    rw [← Measure.map_prod_map _ _ hz hw, hμ σ, hm]
  have hF' : AEMeasurable F ((μ.prod νW).map (Prod.map Rz Rw)) := hprod.symm ▸ hF
  have hcomp : Rp ∘ F = F ∘ Prod.map Rz Rw := by
    funext p
    exact (w2_pathMap_perm I T σ p.1 p.2).symm
  change ((μ.prod νW).map F).map Rp = (μ.prod νW).map F
  rw [hp.aemeasurable.map_map_of_aemeasurable hF, hcomp,
    ← hF'.map_map_of_aemeasurable (hz.prodMap hw).aemeasurable, hprod]

/-- A bounded measurable test integrates against the signed difference
with norm controlled by its bound times the total variation distance. -/
private theorem w2_tv_test {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ C * tvDist μ ν := by
  open VectorMeasure in
  have hμ : μ.toSignedMeasure.Integrable f := by
    change Integrable f μ.toSignedMeasure.variation
    simpa only [Measure.variation_toSignedMeasure] using
      integrable_of_measurable_bound (μ := μ) hf hC
  open VectorMeasure in
  have hν : ν.toSignedMeasure.Integrable f := by
    change Integrable f ν.toSignedMeasure.variation
    simpa only [Measure.variation_toSignedMeasure] using
      integrable_of_measurable_bound (μ := ν) hf hC
  have : IsFiniteMeasure (μ.toSignedMeasure - ν.toSignedMeasure).variation := ⟨by
    simpa only [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist] using etvDist_lt_top μ ν⟩
  open VectorMeasure in
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := μ.toSignedMeasure - ν.toSignedMeasure)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (f := f) (C := C) (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC x))
  open VectorMeasure in
  rw [integral_sub_vectorMeasure hμ hν] at h
  open VectorMeasure in
  change ‖∫ᵛ x, f x ∂<•μ.toSignedMeasure - ∫ᵛ x, f x ∂<•ν.toSignedMeasure‖ ≤ _ at h
  simpa [VectorMeasure.integral_toSignedMeasure, Real.norm_eq_abs, tvDist,
    etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist, Measure.real] using h

/-- The block average of the test function on a prescribed disjoint
collection of ordered coordinate blocks. -/
noncomputable def blockAvg {α : Type*} {N n k : ℕ} (ψ : (Fin k → α) → ℝ)
    (e : Fin n × Fin k → Fin N) (ω : Fin N → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ b : Fin n, ψ (fun i => ω (e (b, i)))

/-- Under an exchangeable law, the pair of any two disjoint ordered
blocks has the same law as the first twice as many coordinates. -/
private theorem w2_marginal_relabel {α J : Type*} [MeasurableSpace α] [Finite J]
    {N : ℕ} (Q : Measure (Fin N → α))
    (hQ : ∀ σ : Equiv.Perm (Fin N), Q.map (fun ω i => ω (σ i)) = Q)
    (f g : J → Fin N) (hf : Function.Injective f) (hg : Function.Injective g) :
    Q.map (fun ω j => ω (f j)) = Q.map (fun ω j => ω (g j)) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  calc
    _ = (Q.map (fun ω i => ω (σ i))).map (fun ω j => ω (f j)) := by rw [hQ σ]
    _ = _ := by
      have h₁ : Measurable (fun ω : Fin N → α => fun j => ω (f j)) :=
        Measurable.of_eval (fun _ => measurable_pi_apply _)
      have h₂ : Measurable (fun ω : Fin N → α => fun i => ω (σ i)) :=
        Measurable.of_eval (fun _ => measurable_pi_apply _)
      rw [Measure.map_map h₁ h₂]
      simp only [Function.comp_def,hσ]

/-- The canonical two-block coordinate split preserves the i.i.d. law. -/
private theorem w2_two_block_prod {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (k : ℕ) :
    let c : Fin k ⊕ Fin k ≃ Fin (2*k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
    let split := fun x : Fin (2*k) → α =>
      ((fun i : Fin k => x (c (Sum.inl i))), fun i : Fin k => x (c (Sum.inr i)))
    (Measure.pi fun _ : Fin (2*k) => P).map split =
      (Measure.pi fun _ : Fin k => P).prod (Measure.pi fun _ : Fin k => P) := by
  intro c split
  let αc := fun _ : Fin k ⊕ Fin k => α
  let e₁ := MeasurableEquiv.piCongrLeft αc c.symm
  let e₂ := MeasurableEquiv.sumPiEquivProdPi αc
  have h₁ : (Measure.pi fun _ : Fin (2*k) => P).map e₁ = Measure.pi fun _ : Fin k ⊕ Fin k => P :=
    Measure.pi_map_piCongrLeft c.symm (fun _ => P)
  have h₂ : (Measure.pi fun _ : Fin k ⊕ Fin k => P).map e₂ =
      (Measure.pi fun _ : Fin k => P).prod (Measure.pi fun _ : Fin k => P) :=
    (measurePreserving_sumPiEquivProdPi (X := αc) (fun _ => P)).map_eq
  have hh : (e₂ : (Fin k ⊕ Fin k → α) → (Fin k → α) × (Fin k → α)) ∘ e₁ = split := by
    funext x
    apply Prod.ext
    · funext i
      change e₁ x (Sum.inl i) = x (c (Sum.inl i))
      have h := MeasurableEquiv.piCongrLeft_apply_apply c.symm (β := αc) x (c (Sum.inl i))
      change e₁ x (c.symm (c (Sum.inl i))) = _ at h
      rwa [c.symm_apply_apply] at h
    · funext i
      change e₁ x (Sum.inr i) = x (c (Sum.inr i))
      have h := MeasurableEquiv.piCongrLeft_apply_apply c.symm (β := αc) x (c (Sum.inr i))
      change e₁ x (c.symm (c (Sum.inr i))) = _ at h
      rwa [c.symm_apply_apply] at h
  rw [← hh, ← Measure.map_map e₂.measurable e₁.measurable, h₁, h₂]

/-- Variance of the block average: the diagonal contributes at most
`4/n`, and every off-diagonal pair is tested against the same two-block
total variation error, with a test bounded in modulus by four. -/
theorem block_variance {α : Type*} [MeasurableSpace α] {N : ℕ} (Q : Measure (Fin N → α)) [IsProbabilityMeasure Q]
    (hQ : ∀ σ : Equiv.Perm (Fin N), Q.map (fun ω i => ω (σ i)) = Q) (P1 : Measure α) [IsProbabilityMeasure P1]
    {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hnk : n * k ≤ N) (e : Fin n × Fin k → Fin N) (he : Function.Injective e)
    (ψ : (Fin k → α) → ℝ) (hψ : Measurable ψ) (hψ1 : ∀ z, |ψ z| ≤ 1) :
    ∫ ω, (blockAvg ψ e ω - ∫ z, ψ z ∂(Measure.pi fun _ : Fin k => P1)) ^ 2 ∂Q
      ≤ 4 / n + 4 * tvDist (firstMarginal (le_trans (Nat.mul_le_mul_right k hn) hnk : 2 * k ≤ N) Q) (Measure.pi fun _ : Fin (2 * k) => P1) := by
  classical
  let Pk := Measure.pi fun _ : Fin k => P1
  let P2 := Measure.pi fun _ : Fin (2*k) => P1
  have h2 : 2*k ≤ N := (Nat.mul_le_mul_right k hn).trans hnk
  let f0 := fun i : Fin (2*k) => Fin.castLE h2 i
  let Q2 := firstMarginal h2 Q
  have hfm : Measurable (fun ω : Fin N → α => fun j => ω (f0 j)) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  have : IsProbabilityMeasure Q2 := (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance
  let m := ∫ ζ, ψ ζ ∂Pk
  let φ := fun ζ => ψ ζ - m
  have hφ : Measurable φ := hψ.sub_const m
  have hφint : ∫ ζ, φ ζ ∂Pk = 0 := by
    rw [show (∫ ζ, φ ζ ∂Pk) = ∫ ζ, ψ ζ - m ∂Pk from rfl,
      integral_sub (integrable_of_measurable_bound hψ hψ1) (integrable_const _)]
    simp [m]
  have hm : |m| ≤ 1 := by
    have hψ' : ∀ᵐ ζ ∂Pk, ‖ψ ζ‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall (fun ζ => by simpa only [Real.norm_eq_abs] using hψ1 ζ)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one, m] using
      (MeasureTheory.norm_integral_le_of_norm_le_const (μ := Pk) hψ')
  have hφ2 ζ : |φ ζ| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hψ1 ζ,hm])
  let X := fun (b : Fin n) (ω : Fin N → α) => φ (fun i => ω (e (b,i)))
  have hXm b : Measurable (X b) := hφ.comp (Measurable.of_eval (fun _ => measurable_pi_apply _))
  have hX b ω : |X b ω| ≤ 2 := hφ2 _
  have hProd (a b : Fin n) (ω : Fin N → α) : |X a ω * X b ω| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (hX a ω) (hX b ω) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hXi (a b : Fin n) : Integrable (fun ω => X a ω * X b ω) Q :=
    integrable_of_measurable_bound ((hXm a).mul (hXm b)) (hProd a b)
  have hTV : 0 ≤ tvDist Q2 P2 := ENNReal.toReal_nonneg
  let c : Fin k ⊕ Fin k ≃ Fin (2*k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  let split := fun x : Fin (2*k) → α =>
    ((fun i : Fin k => x (c (Sum.inl i))), fun i : Fin k => x (c (Sum.inr i)))
  have hsp : Measurable split :=
    (Measurable.of_eval (fun _ => measurable_pi_apply _)).prodMk
      (Measurable.of_eval (fun _ => measurable_pi_apply _))
  let G := fun x : Fin (2*k) → α => φ (split x).1 * φ (split x).2
  have hG : Measurable G := ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd)).comp hsp
  have hG4 x : |G x| ≤ 4 := by
    dsimp only [G]
    rw [abs_mul]
    exact (mul_le_mul (hφ2 _) (hφ2 _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hGP : ∫ x, G x ∂P2 = 0 := by
    have hsp' : P2.map split = Pk.prod Pk := w2_two_block_prod P1 k
    have hF : StronglyMeasurable (fun x : (Fin k → α) × (Fin k → α) =>
        φ x.1 * φ x.2) := ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd)).stronglyMeasurable
    change ∫ x, φ (split x).1 * φ (split x).2 ∂P2 = 0
    rw [← integral_map hsp.aemeasurable hF.aestronglyMeasurable, hsp',
      integral_prod_mul, hφint, zero_mul]
  have hcross (a b : Fin n) (hab : a ≠ b) :
      ∫ ω, X a ω * X b ω ∂Q ≤ 4 * tvDist Q2 P2 := by
    let j : Fin k ⊕ Fin k → Fin n × Fin k := Sum.elim (fun i => (a,i)) (fun i => (b,i))
    have hj : Function.Injective j := by
      intro x y h
      cases x <;> cases y <;> simp_all [j]
    let f := fun j' : Fin (2*k) => e (j (c.symm j'))
    have hfm' : Measurable (fun ω : Fin N → α => fun j' => ω (f j')) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    have hsame : Q2 = Q.map (fun ω j' => ω (f j')) :=
      w2_marginal_relabel Q hQ f0 f (Fin.castLE_injective h2) (he.comp (hj.comp c.symm.injective))
    have htest := w2_tv_test Q2 P2 G hG 4 hG4
    rw [hGP, sub_zero] at htest
    have hmap : (∫ x, G x ∂Q2) = ∫ ω, X a ω * X b ω ∂Q := by
      rw [hsame, integral_map hfm'.aemeasurable hG.stronglyMeasurable.aestronglyMeasurable]
      simp [G,split,X,f,j]
    rw [hmap] at htest
    exact (le_abs_self _).trans htest
  have hpair (a b : Fin n) :
      (∫ ω, X a ω * X b ω ∂Q) ≤ (if a = b then 4 else 0) + 4 * tvDist Q2 P2 := by
    by_cases hab : a = b
    · simp only [ite_eq_left hab]
      have hi : (∫ ω, X a ω * X b ω ∂Q) ≤ ∫ _ω : Fin N → α, (4 : ℝ) ∂Q :=
        integral_mono (hXi a b) (integrable_const _) (fun ω =>
          (le_abs_self _).trans (hProd a b ω))
      simp only [integral_const, probReal_univ, one_smul] at hi
      linarith
    · simp only [ite_eq_right hab, zero_add]
      exact hcross a b hab
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hexpand (ω : Fin N → α) :
      (blockAvg ψ e ω - m)^2 = ((n : ℝ)⁻¹)^2 * ∑ a, ∑ b, X a ω * X b ω := by
    have hsum : ∑ b, X b ω = (∑ b : Fin n, ψ (fun i => ω (e (b,i)))) - n*m := by
      simp [X,φ,Finset.sum_sub_distrib]
    have hh : ∑ a, ∑ b, X a ω * X b ω = (∑ b, X b ω)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    rw [hh,hsum,blockAvg]
    field_simp
  have hs (a : Fin n) : Integrable (fun ω => ∑ b, X a ω * X b ω) Q :=
    integrable_finsetSum _ (fun b _ => hXi a b)
  change (∫ ω, (blockAvg ψ e ω - m)^2 ∂Q) ≤ 4/n + 4*tvDist Q2 P2
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => hs a)]
  simp_rw [integral_finsetSum _ (fun b (_ : b ∈ Finset.univ) => hXi _ b)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun b _ => hpair a b) (sq_nonneg _)).trans ?_
  change _ ≤ 4 / n + 4 * tvDist Q2 P2
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  <;> ring_nf <;> exact le_rfl

end VPFPChaos

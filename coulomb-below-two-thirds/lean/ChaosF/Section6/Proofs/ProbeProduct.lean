module
public import ChaosF.Section6.Proofs.ProbeFubini
public import ChaosF.Section6.Proofs.ProbeProbability
public import ChaosF.Section6.Proofs.ProbeTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem probe_factor (K κ R z w : ℝ) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hR : 0 < R) (hz : 0 < z) (hw : 0 < w) :
    ENNReal.ofReal (w/z) * (ENNReal.ofReal K * ENNReal.ofReal (4*(κ*z)/R)^3) * ENNReal.ofReal (56*R/w) =
    ENNReal.ofReal (3584*K*κ^3*(z/R)^2) := by
  rw [←ENNReal.ofReal_pow (by positivity : 0 ≤ 4*(κ*z)/R),
    ←ENNReal.ofReal_mul hK,←ENNReal.ofReal_mul (by positivity : 0 ≤ w/z),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ w/z*(K*(4*(κ*z)/R)^3))]
  congr 1
  field_simp
  ring

theorem probe_product_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A κ₀ : ℝ) (hA : 20 ≤ A) (hκ : 0 < κ₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N), IsMatching M →
      (∀ e, scBf N / 2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) → ∀ z : Fin n → ℝ, (∀ e, z e ∈ Icc (F.E.ε N) (scRho N)) → ∀ (ξ : Fin N → Pos) (S₁ : Finset (Fin n)),
        ∫⁻ ω, ∏ e ∈ S₁, ENNReal.ofReal (‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ / z e) *
            volume {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh (glue M ξ ω)) (M e).1 (M e).2 t).1‖ ≤ κ₀ * z e} ∂(Measure.pi (F.pairLaw s Zh M)) ≤
          ∏ e ∈ S₁, if ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ A * scRf N then ENNReal.ofReal (C * (z e / scRf N) ^ 2) else 0 := by
  classical
  obtain ⟨C₀,hC₀,N₁,hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₂,hsc⟩ := probe_scales Cf κ₀ hκ Bs
  have hψc : Continuous P.ψ := hP.ψ.smooth.continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Pos) 1 |>.image hψc).bddAbove
  let K := (1+C₀)*(max 1 B)
  have hK : 0 < K := mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hψ (x : Pos) : P.ψ x ≤ max 1 B := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (hB ⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩).trans (le_max_right _ _)
    · rw [hP.ψ.support x (lt_of_not_ge hx)]
      exact zero_le_one.trans (le_max_left _ _)
  refine ⟨3584*K*κ₀^3,by positivity,max N₁ N₂,?_⟩
  intro F N s hN h Zh n M hM hfast z hz ξ S₁
  obtain ⟨hexp,hsmall,hκρ,hfastsmall⟩ := hsc N (le_trans (le_max_right _ _) hN) h.two
  obtain ⟨_,hp,hunit,hdev⟩ := hdens F N s (le_trans (le_max_left _ _) hN) h
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have heps : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hzpos (e : Fin n) : 0 < z e := heps.trans_le (hz e).1
  let w := fun e : Fin n => ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖
  have hw (e : Fin n) : 0 < w e := (half_pos hb).trans_le (hfast e)
  have hR1 := (od_scRf_bounds (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)).2
  have hfc : Continuous (F.E.f s) := od_slice_cont h.env.data ⟨by linarith [h.ok.start,h.mem.1,h.env.data.pad_pos],by linarith [h.ok.stop,h.mem.2,h.env.data.pad_pos]⟩
  let g := fun e : Fin n => fun x : Pos => ENNReal.ofReal (F.offDens N s (Zh (M e).1) x)
  let ν := fun e : Fin n => F.offLaw N s (Zh (M e).2)
  have hg (e : Fin n) : Measurable (g e) := by
    have hc : Continuous (fun x : Pos => F.P.ψ x * F.E.f s ((Zh (M e).1).1-scRf N • x,(Zh (M e).1).2) / F.hatDens N s (Zh (M e).1)) :=
      ((h.prof ▸ hψc).mul (od_shift_cont hfc (scRf N) (Zh (M e).1))).div_const _
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hgK (e : Fin n) (x : Pos) : g e x ≤ ENNReal.ofReal K := by
    apply ENNReal.ofReal_le_ofReal
    have hh := (abs_le.mp ((hdev (Zh (M e).1)).2.2.2 x)).2
    have h1 : C₀*scRf N*P.ψ x ≤ C₀ * P.ψ x := by
      calc
        _ ≤ C₀*1*P.ψ x := by gcongr; exact hP.ψ.nonneg x
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (hψ x) (show 0 ≤ 1+C₀ by linarith)
    change F.offDens N s (Zh (M e).1) x ≤ K
    unfold K
    linarith
  have hgU (e : Fin n) (x : Pos) (hx : 1 < ‖x‖) : g e x = 0 := by
    unfold g Pred.offDens
    rw [h.prof,hP.ψ.support x hx]
    simp
  have hgp : ∀ e, IsProbabilityMeasure (volume.withDensity (g e)) := fun e => hp _
  haveI : ∀ e, IsProbabilityMeasure (ν e) := fun e => hp _
  haveI : ∀ e, IsProbabilityMeasure (F.pairLaw s Zh M e) := fun e => by
    unfold Pred.pairLaw
    exact @MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (hp _) (hp _)
  let p := fun e : Fin n => e ∈ S₁
  letI : DecidablePred p := fun e => S₁.decidableMem e
  letI : Fintype {e // p e} := Subtype.fintype p
  let V : {e // p e} → (Fin n → Pos × Pos) → Set ℝ :=
    fun e ω => probeVisit (F := F) s Zh M ξ e (κ₀*z e) ω
  let J : {e // p e} → Set ℝ := fun e => probeTimeSet (F := F) s Zh (M e).1 (M e).2
  let q := fun e : {e // p e} => ENNReal.ofReal K * ENNReal.ofReal (4*(κ₀*z e)/scRf N)^3
  have hV : ∀ e, MeasurableSet {a : (Fin n → Pos × Pos) × ℝ | a.2 ∈ V e a.1} :=
    fun e => probe_visit_joint_meas s Zh M ξ e (κ₀*z e) P Bs T pad Cf cf h
  have hJ : ∀ e, MeasurableSet (J e) := fun e => probe_time_meas s Zh P Bs T pad Cf cf h (M e).1 (M e).2
  have hsub : ∀ e ω, V e ω ⊆ J e := fun e ω =>
    probe_time_support s Zh P Bs T pad Cf cf κ₀ (z e) h hexp hκ.le (hz e).2 hκρ (glue M ξ ω) (probe_glue_unit M ξ ω) (M e).1 (M e).2
  have hprob : ∀ t : {e // p e} → ℝ, (∀ e, t e ∈ J e) →
      (Measure.pi (F.pairLaw s Zh M)) {ω | ∀ e, t e ∈ V e ω} ≤ ∏ e, q e := by
    intro t ht
    exact probe_event_prob s Zh M hM ξ p t (fun e => κ₀*z e) P Bs T pad Cf cf h hexp hsmall (fun e => (ht e).1)
      (fun e => mul_nonneg hκ.le (hzpos e).le) hR hτ g hg hgp ν (ENNReal.ofReal K) hgK hgU
  have hfub := probe_fubini (Measure.pi (F.pairLaw s Zh M)) V hV J hJ hsub (∏ e, q e) hprob
  let a := fun e : {e // p e} => ENNReal.ofReal (w e/z e)
  have hfin : (∏ e, a e) ≠ ∞ := by
    exact ENNReal.prod_ne_top (fun e _ => ENNReal.ofReal_ne_top)
  have hJ' (e : {e // p e}) : volume (J e) ≤
      if ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ A*scRf N
        then ENNReal.ofReal (56*scRf N/w e) else 0 := by
    split_ifs with hh
    · exact probe_time_bound s Zh P Bs T pad Cf cf h (M e).1 (M e).2 hfastsmall (hfast e)
    · have hJ₀ : J e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hh ⟨t,⟨h.mem.1.trans ht.1.1,ht.1.2⟩,ht.2.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩
      rw [hJ₀,measure_empty]
  simp_rw [Finset.prod_subtype S₁ (p := p) (fun _ => Iff.rfl)]
  change ∫⁻ ω, ∏ e, a e * volume (V e ω) ∂(Measure.pi (F.pairLaw s Zh M)) ≤ _
  simp_rw [Finset.prod_mul_distrib]
  rw [lintegral_const_mul' _ _ hfin]
  calc
    _ ≤ (∏ e, a e) * ((∏ e, q e)*∏ e, volume (J e)) := by gcongr
    _ = ∏ e, a e * q e * volume (J e) := by
      rw [Finset.prod_mul_distrib (f := fun e => a e * q e) (g := fun e => volume (J e)),
        Finset.prod_mul_distrib (f := a) (g := q),mul_assoc]
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro e _
      calc
        _ ≤ a e * q e * (if ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ A*scRf N
          then ENNReal.ofReal (56*scRf N/w e) else 0) := by gcongr; exact hJ' e
        _ = _ := by
          split_ifs
          · exact probe_factor K κ₀ (scRf N) (z e) (w e) hK.le hκ.le hR (hzpos e) (hw e)
          · simp
end ChaosF.Proofs

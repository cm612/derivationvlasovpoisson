module
public import RieszChaos.ProofsB.InfoData.VariantForceRow
public import RieszChaos.ProofsB.InfoData.PairMoment

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Fubini for a finite product measure with product integrand
(`[0, ∞]`-valued; bookkeeping for the product law of TeX 93). -/
private theorem w1_lintegral_fin_prod_pi {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp']
          · simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
              Fin.zero_succAbove, cast_eq, Fin.cons_zero]
          · exact (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)).aemeasurable
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul]
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- Density formula for independent, not necessarily identically
distributed, phase-space coordinates. -/
theorem w1_product_measure_hetero {N : ℕ} (g : Fin N→Phase→ℝ)
    (hg : ∀ i,Measurable (g i)) (hn : ∀ i z,0≤g i z) :
    (Measure.pi fun i=>oneParticleMeasure (g i))=
      (volume : Measure (Config N)).withDensity (fun Z=>ENNReal.ofReal (∏ i,g i (Z i))) := by
  have hf (i : Fin N) : Measurable (fun z : Phase => ENNReal.ofReal (g i z)) := ENNReal.measurable_ofReal.comp (hg i)
  haveI (i : Fin N) : SigmaFinite (oneParticleMeasure (g i)) := by
    unfold oneParticleMeasure
    infer_instance
  have he : (fun Z : Config N=>ENNReal.ofReal (∏ i,g i (Z i)))=fun Z=>∏ i,ENNReal.ofReal (g i (Z i)) := by
    funext Z
    exact ENNReal.ofReal_prod_of_nonneg fun i _=>hn i (Z i)
  rw [he]
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (g i (Z i))) =
      fun Z => ∏ i, (s i).indicator (fun z => ENNReal.ofReal (g i z)) (Z i) := by
    funext Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.1 hZ i)]
    · rw [Set.indicator_of_notMem hZ]
      obtain ⟨i, hi⟩ : ∃ i, Z i ∉ s i := by
        by_contra hcon
        push Not at hcon
        exact hZ (Set.mem_univ_pi.2 hcon)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hvol : (volume : Measure (Config N)) = Measure.pi (fun _ : Fin N => (volume : Measure Phase)) := rfl
  rw [hind, hvol, w1_lintegral_fin_prod_pi (μ := fun _ : Fin N => (volume : Measure Phase))
    (fun i => (s i).indicator (fun z => ENNReal.ofReal (g i z))) (fun i => (hf i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i)]
  show _ = (volume.withDensity _) (s i)
  rw [withDensity_apply _ (hs i)]

/-- Exact pair marginal for an independent population with different
one-particle measures. -/
theorem w1_lintegral_pair_hetero {E : Type*} [MeasurableSpace E]
    (N : ℕ) (μ : Fin N→Measure E) [∀ i,IsProbabilityMeasure (μ i)]
    (i j : Fin N) (hij : i≠j) (K : E×E→ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ Z : Fin N→E,K (Z i,Z j) ∂(Measure.pi μ)=
      ∫⁻ x,∫⁻ y,K (x,y) ∂μ j ∂μ i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let α : Fin (n+1)→Type _ := fun _=>E
    let e := MeasurableEquiv.piFinSuccAbove α i
    have hmp := measurePreserving_piFinSuccAbove μ i
    obtain ⟨j',hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    let G := fun p : E×(Fin n→E)=>K (p.1,p.2 j')
    have hG : Measurable G := hK.comp (measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd))
    have hcomp : (fun Z : Fin (n+1)→E=>K (Z i,Z j))=fun Z=>G (e Z) := by
      funext Z
      simp [G,e,Fin.removeNth_apply,hj']
    rw [hcomp,hmp.lintegral_comp hG]
    rw [lintegral_prod G hG.aemeasurable]
    apply lintegral_congr
    intro x
    rw [←hj']
    exact (measurePreserving_eval (μ:=fun k : Fin n=>μ (i.succAbove k)) j').lintegral_comp
      (hK.comp (measurable_const.prodMk measurable_id))

/-- One-coordinate replacement density. It is exactly one W factor,
not a comparison that multiplies the normalization constants over N. -/
noncomputable def w1_replaceDensity {N : ℕ} (q : Phase→ℝ) (i : Fin N) (Z : Config N) : ℝ :=
  fixedW (Z i)*∏ j∈univ.erase i,q (Z j)

theorem w1_replaceDensity_hetero {N : ℕ} (q : Phase→ℝ) (i : Fin N) (Z : Config N) :
    w1_replaceDensity q i Z=∏ j : Fin N,(if j=i then fixedW else q) (Z j) := by
  classical
  unfold w1_replaceDensity
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finset.mem_erase.mp hj |>.1]

end RieszChaos.ProofsB

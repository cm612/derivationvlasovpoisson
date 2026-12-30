module
public import ChaosF.Gen.Defs
public import ChaosF.Section5.Proofs.SpatialDensityJets
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.VP.Apriori.Frame

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter CoulombCutoff
open scoped Topology ContDiff

noncomputable local instance denOp1Group : NormedAddCommGroup (Pos →L[ℝ] ℝ) := inferInstance
noncomputable local instance denOp1Space : NormedSpace ℝ (Pos →L[ℝ] ℝ) := inferInstance
noncomputable local instance denOp2Group : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) := inferInstance
noncomputable local instance denOp2Space : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) := inferInstance
noncomputable local instance denOp3Group : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] ℝ))) := inferInstance
noncomputable local instance denOp3Space : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] ℝ))) := inferInstance

/-- Every spatial slice with the data's exponential envelope has the
local integrable domination needed for differentiation under velocity
integration. -/
lemma spatial_integral_envelope {Y : Type*} [NormedAddCommGroup Y]
    {T pad C c : ℝ} (hT : 0 ≤ T) (hp : 0 < pad) (hC : 0 ≤ C) (hc : 0 < c)
    (g : (ℝ×Pos)×Pos → Y)
    (hg : ContinuousOn g ((paddedWindow T pad ×ˢ (univ:Set Pos)) ×ˢ (univ:Set Pos)))
    (hb : ∀ t ∈ paddedWindow T pad,∀ v x,‖g ((t,v),x)‖ ≤ C*Real.exp (-c*(‖x‖+‖v‖))) :
    IntegralEnvelope volume (fun t x v=>g ((fieldClamp T pad t,v),x)) := by
  have h1 (t : ℝ) (x v : Pos) : ‖g ((fieldClamp T pad t,v),x)‖ ≤ C*Real.exp (-(c*‖v‖)) := by
    apply (hb _ (fieldClamp_mem hT hp t) v x).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg x]
  refine ⟨?_,?_,?_⟩
  · intro t x
    have hcont : Continuous (fun v : Pos=>g ((fieldClamp T pad t,v),x)) :=
      hg.comp_continuous ((continuous_const.prodMk continuous_id).prodMk continuous_const)
        (fun v=>⟨⟨fieldClamp_mem hT hp t,mem_univ _⟩,mem_univ _⟩)
    exact hcont.aestronglyMeasurable
  · exact Eventually.of_forall fun v=>hg.comp_continuous
      (((fieldClamp_continuous T pad).comp continuous_fst).prodMk continuous_const |>.prodMk continuous_snd)
      (fun p=>⟨⟨fieldClamp_mem hT hp p.1,mem_univ _⟩,mem_univ _⟩)
  · intro x
    exact ⟨fun v=>C*Real.exp (-(c*‖v‖)),(integrable_exp_neg_const_mul_norm hc).const_mul C,
      Eventually.of_forall fun v t x _=>h1 t x v⟩

lemma spatial_integral_decay {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T pad C c : ℝ} (hT : 0≤T) (hp : 0<pad) (hC : 0≤C) (hc : 0<c)
    (g : (ℝ×Pos)×Pos → Y)
    (hb : ∀ t ∈ paddedWindow T pad,∀ v x,‖g ((t,v),x)‖ ≤ C*Real.exp (-c*(‖x‖+‖v‖)))
    (t : ℝ) (x : Pos) :
    ‖∫ v,g ((fieldClamp T pad t,v),x)‖ ≤
      (C*(∫ v : Pos,Real.exp (-(c*‖v‖))))*Real.exp (-(c*‖x‖)) := by
  have hi := ((integrable_exp_neg_const_mul_norm hc).const_mul (C*Real.exp (-(c*‖x‖))))
  calc
    _ ≤ ∫ v : Pos,C*Real.exp (-(c*‖x‖))*Real.exp (-(c*‖v‖)) :=
      norm_integral_le_of_norm_le hi (Eventually.of_forall fun v=>by
        rw [mul_assoc,← Real.exp_add,show -(c*‖x‖)+ -(c*‖v‖)= -c*(‖x‖+‖v‖) by ring]
        exact hb _ (fieldClamp_mem hT hp t) v x)
    _ = _ := by rw [integral_const_mul]; ring

noncomputable def clampedDensity (T pad : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :=
  spatialDensity f (fieldClamp T pad t) x

/-- Spatial jets through order three of the integrated density, jointly
continuous in the clamped time and x. All four jets retain the same
exponential spatial envelope. -/
theorem clampedDensity_jets {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) :
    let ρ := clampedDensity T pad f
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    Jet2 ρ ∧ Jet2 (fun t=>fderiv ℝ (ρ t)) ∧
      (∀ t x, ‖ρ t x‖ ≤ D*Real.exp (-(c*‖x‖))) ∧
      (∀ t x, ‖fderiv ℝ (ρ t) x‖ ≤ D*Real.exp (-(c*‖x‖))) ∧
      (∀ t x, ‖fderiv ℝ (fderiv ℝ (ρ t)) x‖ ≤ D*Real.exp (-(c*‖x‖))) ∧
      (∀ t x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (ρ t))) x‖ ≤ D*Real.exp (-(c*‖x‖))) := by
  let F₀ := fun t x v=>spatialSlice f (fieldClamp T pad t) v x
  let F₁ := fun t x v=>spatialSlice1 f (fieldClamp T pad t) v x
  let F₂ := fun t x v=>spatialSlice2 f (fieldClamp T pad t) v x
  let F₃ := fun t x v=>spatialSlice3 f (fieldClamp T pad t) v x
  obtain ⟨hj₀,hj₁,hj₂,hj₃⟩ := spatialSlice_joint hf
  have hb₀ (t : ℝ) (ht : t∈paddedWindow T pad) (v x : Pos) := (spatialSlice_bounds hf ht x v).1
  have hb₁ (t : ℝ) (ht : t∈paddedWindow T pad) (v x : Pos) := (spatialSlice_bounds hf ht x v).2.1
  have hb₂ (t : ℝ) (ht : t∈paddedWindow T pad) (v x : Pos) := (spatialSlice_bounds hf ht x v).2.2.1
  have hb₃ (t : ℝ) (ht : t∈paddedWindow T pad) (v x : Pos) := (spatialSlice_bounds hf ht x v).2.2.2
  have henv₀ : IntegralEnvelope volume F₀ := spatial_integral_envelope hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos _ hj₀.continuousOn hb₀
  have henv₁ : IntegralEnvelope volume F₁ := spatial_integral_envelope hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos _ hj₁.continuousOn hb₁
  have henv₂ : IntegralEnvelope volume F₂ := spatial_integral_envelope hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos _ hj₂.continuousOn hb₂
  have henv₃ : IntegralEnvelope volume F₃ := spatial_integral_envelope hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos _ hj₃.continuousOn hb₃
  have hS (t : ℝ) (v : Pos) : ContDiff ℝ ∞ (spatialSlice f (fieldClamp T pad t) v) :=
    (density_slice_smooth hf (fieldClamp_mem hf.T_pos.le hf.pad_pos t)).comp (contDiff_id.prodMk contDiff_const)
  have hS₁ (t : ℝ) (v : Pos) : ContDiff ℝ ∞ (spatialSlice1 f (fieldClamp T pad t) v) :=
    (hS t v).fderiv_right (by simp)
  have hS₂ (t : ℝ) (v : Pos) : ContDiff ℝ ∞ (spatialSlice2 f (fieldClamp T pad t) v) :=
    (hS₁ t v).fderiv_right (by simp)
  obtain ⟨h₀,e₀⟩ := integral_jet_step henv₀ henv₁
    (fun t=>Eventually.of_forall fun v x=>( (hS t v).differentiable (by norm_num) x).hasFDerivAt)
  obtain ⟨h₁,e₁⟩ := integral_jet_step henv₁ henv₂
    (fun t=>Eventually.of_forall fun v x=>((hS₁ t v).differentiable (by norm_num) x).hasFDerivAt)
  obtain ⟨h₂,e₂⟩ := integral_jet_step henv₂ henv₃
    (fun t=>Eventually.of_forall fun v x=>((hS₂ t v).differentiable (by norm_num) x).hasFDerivAt)
  let ρ := fun t x=>∫ v,F₀ t x v
  have he₀ : (fun t=>fderiv ℝ (ρ t)) = fun t x=>∫ v,F₁ t x v := funext fun t=>funext (e₀ t)
  have he₁ : (fun t=>fderiv ℝ (fderiv ℝ (ρ t))) = fun t x=>∫ v,F₂ t x v := by
    rw [show (fun t=>fderiv ℝ (fderiv ℝ (ρ t))) = (fun t=>fderiv ℝ ((fun t=>fderiv ℝ (ρ t)) t)) from rfl,he₀]
    exact funext fun t=>funext (e₁ t)
  have he₂ : (fun t=>fderiv ℝ (fderiv ℝ (fderiv ℝ (ρ t)))) = fun t x=>∫ v,F₃ t x v := by
    rw [show (fun t=>fderiv ℝ (fderiv ℝ (fderiv ℝ (ρ t)))) = (fun t=>fderiv ℝ ((fun t=>fderiv ℝ (fderiv ℝ (ρ t))) t)) from rfl,he₁]
    exact funext fun t=>funext (e₂ t)
  have hJ1 : Jet2 ρ := ⟨h₀,by rw [he₀]; exact h₁⟩
  have hJ2 : Jet2 (fun t=>fderiv ℝ (ρ t)) := ⟨by rw [he₀]; exact h₁,by rw [he₁]; exact h₂⟩
  refine ⟨hJ1,hJ2,?_,?_,?_,?_⟩
  · intro t x
    change ‖∫ v, spatialSlice f (fieldClamp T pad t) v x‖ ≤ _
    exact spatial_integral_decay hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos (fun p=>spatialSlice f p.1.1 p.1.2 p.2) hb₀ t x
  · intro t x
    change ‖fderiv ℝ (ρ t) x‖ ≤ _
    rw [congrFun (congrFun he₀ t) x]
    exact spatial_integral_decay hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos (fun p=>spatialSlice1 f p.1.1 p.1.2 p.2) hb₁ t x
  · intro t x
    change ‖fderiv ℝ (fderiv ℝ (ρ t)) x‖ ≤ _
    rw [congrFun (congrFun he₁ t) x]
    exact spatial_integral_decay hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos (fun p=>spatialSlice2 f p.1.1 p.1.2 p.2) hb₂ t x
  · intro t x
    change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (ρ t))) x‖ ≤ _
    rw [congrFun (congrFun he₂ t) x]
    exact spatial_integral_decay hf.T_pos.le hf.pad_pos hf.C_pos.le hf.c_pos (fun p=>spatialSlice3 f p.1.1 p.1.2 p.2) hb₃ t x

end ChaosF.Proofs

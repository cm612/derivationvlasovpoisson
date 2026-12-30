module
public import ChaosF.Gen.Defs
public import ChaosF.Setting.Basic
public import ChaosF.Section5.Proofs.TangentFlowC3
public import ChaosF.Section5.Proofs.IntegralJets

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable local instance densityOp1Group : NormedAddCommGroup (Pos →L[ℝ] ℝ) := inferInstance
noncomputable local instance densityOp1Space : NormedSpace ℝ (Pos →L[ℝ] ℝ) := inferInstance
noncomputable local instance densityOp2Group : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) := inferInstance
noncomputable local instance densityOp2Space : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) := inferInstance

/-- A time clamp strictly inside the padded window; it is merely
continuous, which is sufficient for spatial jets. -/
noncomputable def fieldClamp (T pad t : ℝ) : ℝ := max (-pad/2) (min (T+pad/2) t)

lemma fieldClamp_continuous (T pad : ℝ) : Continuous (fieldClamp T pad) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma fieldClamp_mem {T pad : ℝ} (hT : 0≤T) (hp : 0<pad) (t : ℝ) :
    fieldClamp T pad t ∈ paddedWindow T pad := by
  unfold fieldClamp paddedWindow
  have h1 : -pad/2 ≤ max (-pad/2) (min (T+pad/2) t) := le_max_left _ _
  have h2 : max (-pad/2) (min (T+pad/2) t) ≤ T+pad/2 :=
    max_le (by linarith) (min_le_left _ _)
  exact ⟨by linarith,by linarith⟩

lemma fieldClamp_eq {T pad s : ℝ} (hs : s ∈ Icc (-pad/2) (T+pad/2)) :
    fieldClamp T pad s=s := by
  unfold fieldClamp
  rw [min_eq_right hs.2,max_eq_right hs.1]

noncomputable def spatialSlice (f : ℝ → Phase → ℝ) (t : ℝ) (v x : Pos) : ℝ := f t (x,v)
noncomputable def spatialSlice1 (f : ℝ → Phase → ℝ) (t : ℝ) (v : Pos) := fderiv ℝ (spatialSlice f t v)
noncomputable def spatialSlice2 (f : ℝ → Phase → ℝ) (t : ℝ) (v : Pos) := fderiv ℝ (spatialSlice1 f t v)
noncomputable def spatialSlice3 (f : ℝ → Phase → ℝ) (t : ℝ) (v : Pos) := fderiv ℝ (spatialSlice2 f t v)

lemma density_slice_smooth {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ ∞ (f t) := by
  have h := hf.smooth.comp (s:=univ) (((contDiff_const (c:=t)).prodMk contDiff_id).contDiffOn)
    (fun z _=>⟨ht,mem_univ _⟩)
  exact contDiffOn_univ.mp h

/-- Jointly smooth derivatives with respect to the spatial slot only, on
the padded time window. This uses partial, not total time derivatives. -/
lemma spatialSlice_joint {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) :
    let U := (paddedWindow T pad ×ˢ (univ : Set Pos)) ×ˢ (univ : Set Pos)
    ContDiffOn ℝ ∞ (fun p : (ℝ×Pos)×Pos => spatialSlice f p.1.1 p.1.2 p.2) U ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ×Pos)×Pos => spatialSlice1 f p.1.1 p.1.2 p.2) U ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ×Pos)×Pos => spatialSlice2 f p.1.1 p.1.2 p.2) U ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ×Pos)×Pos => spatialSlice3 f p.1.1 p.1.2 p.2) U := by
  let U := (paddedWindow T pad ×ˢ (univ : Set Pos)) ×ˢ (univ : Set Pos)
  let F := fun (p : ℝ×Pos) x=>spatialSlice f p.1 p.2 x
  let F₁ := fun (p : ℝ×Pos) x=>spatialSlice1 f p.1 p.2 x
  let F₂ := fun (p : ℝ×Pos) x=>spatialSlice2 f p.1 p.2 x
  let F₃ := fun (p : ℝ×Pos) x=>spatialSlice3 f p.1 p.2 x
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) U := by
    apply hf.smooth.comp (f:=fun p : (ℝ×Pos)×Pos=>(p.1.1,(p.2,p.1.2))) (s:=U) (by fun_prop)
    exact fun p hp=>⟨hp.1.1,mem_univ _⟩
  have hF₁ : ContDiffOn ℝ ∞ (Function.uncurry F₁) U := by
    exact ContDiffOn.fderiv_right isOpen_univ (n:=∞) (by simpa using hF)
  have hF₂ : ContDiffOn ℝ ∞ (Function.uncurry F₂) U := by
    exact ContDiffOn.fderiv_right isOpen_univ (n:=∞) (by simpa using hF₁)
  have hF₃ : ContDiffOn ℝ ∞ (Function.uncurry F₃) U := by
    exact ContDiffOn.fderiv_right isOpen_univ (n:=∞) (by simpa using hF₂)
  exact ⟨hF,hF₁,hF₂,hF₃⟩

/-- Uniform spatial slice bounds, including the third derivative. -/
lemma spatialSlice_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    let B := C*Real.exp (-c*(‖x‖+‖v‖))
    ‖spatialSlice f t v x‖ ≤ B ∧ ‖spatialSlice1 f t v x‖ ≤ B ∧
      ‖spatialSlice2 f t v x‖ ≤ B ∧ ‖spatialSlice3 f t v x‖ ≤ B := by
  let L := ContinuousLinearMap.inl ℝ Pos Pos
  let b : Phase := (0,v)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y=>by simp [L,Prod.norm_def]
  have hAff (n : ℕ) (hn : n≤3) : ‖iteratedFDeriv ℝ n (spatialSlice f t v) x‖ ≤ C*Real.exp (-c*(‖x‖+‖v‖)) := by
    have he : (fun x=>f t (L x+b)) = spatialSlice f t v := by
      funext y
      simp [L,b,spatialSlice]
    rw [← he]
    have hh := norm_iteratedFDeriv_affine_le (f t) L b n ((density_slice_smooth hf ht).of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))) x
    have hx : L x+b=(x,v) := by simp [L,b]
    rw [hx] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hf.density_derivatives t ht (x,v) n hn))
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hAff 0 (by norm_num)
  · simpa only [norm_iteratedFDeriv_one,spatialSlice1] using hAff 1 (by norm_num)
  · unfold spatialSlice2 spatialSlice1
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hAff 2 (by norm_num)
  · unfold spatialSlice3 spatialSlice2 spatialSlice1
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact hAff 3 (by norm_num)

end ChaosF.Proofs

module
public import ChaosF.Section4.Proofs.PointwiseExteriorSecant
public import ChaosF.Section4.Proofs.PointwiseContinuity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Position displacement is bounded by h times the scaled error
witness, and all reference/physical marks are continuous. -/
theorem pointwise_mark_cont {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (Z : ℝ→Config N) (hZ : E.Solution Z) (back : Bool) (i : Fin N) :
    ContinuousOn (fun t=>Z t i) (Icc I.a I.b) ∧ ContinuousOn (fun t=>I.ref E Z back t i) (Icc I.a I.b) := by
  have hphys : Continuous Z := continuous_iff_continuousAt.2 fun t=>(hZ.2 t).continuousAt
  have hw (t : ℝ) (ht' : t∈Icc I.a I.b) : t∈paddedWindow E.T pad :=
    ⟨by linarith [ht.start,ht'.1,hE.data.pad_pos],by linarith [ht.stop,ht'.2,hE.data.pad_pos]⟩
  have hs : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',ht.order]
  refine ⟨((continuous_apply i).comp hphys).continuousOn,?_⟩
  intro t ht'
  exact (hE.flow.deriv _ (hw _ hs) _ (hw _ ht') _).continuousAt.continuousWithinAt

theorem pointwise_relative_move {N : ℕ} {E : Env} (I : Step N) (Z : ℝ→Config N) (back : Bool)
    (t : ℝ) (i j : Fin N) :
    ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
      ‖(Z t i).1-(I.ref E Z back t i).1‖+‖(Z t j).1-(I.ref E Z back t j).1‖ := by
  rw [show ((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)=
    ((Z t i).1-(I.ref E Z back t i).1)-((Z t j).1-(I.ref E Z back t j).1) by abel]
  exact norm_sub_le _ _

theorem pointwise_dev_position {N : ℕ} {E : Env} (I : Step N) (hh : 0<I.h) (Z : ℝ→Config N)
    (back : Bool) (t : ℝ) (i : Fin N) (s : ℝ) (hs : ‖I.dev E Z back t i‖≤s) :
    ‖(Z t i).1-(I.ref E Z back t i).1‖≤I.h*s := by
  have h := (norm_fst_le (I.dev E Z back t i)).trans hs
  change ‖I.h⁻¹ • ((Z t i).1-(I.ref E Z back t i).1)‖≤s at h
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),←div_eq_inv_mul] at h
  exact (div_le_iff₀ hh).1 h |>.trans_eq (by ring)

/-- Nonnegative matrix and the exact integration of a pointwise
kernel secant with a uniform displacement bound. -/
theorem pointwise_Bker_nonneg {N : ℕ} {E : Env} (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h)
    (hd : 0<I.d) (back : Bool) (x y : Phase) : 0≤I.Bker E back I.d x y := by
  unfold Step.Bker
  exact mul_nonneg (div_nonneg (by unfold charge; positivity) hh.le)
    (intervalIntegral.integral_nonneg ht.order (fun _ _=>by positivity))

theorem pointwise_integral_secant {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (back : Bool) (i j : Fin N) (K : Pos→Pos) (hK : Continuous K)
    (M : ℝ)
    (hbound : ∀ t∈Icc I.a I.b,
      ‖K ((Z t i).1-(Z t j).1)-K ((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        M*((max I.d ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖)^3)⁻¹) :
    I.fdiff E Z K back i j≤M*I.h*I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) := by
  obtain ⟨hi,hri⟩ := pointwise_mark_cont hE I ht Z hZ back i
  obtain ⟨hj,hrj⟩ := pointwise_mark_cont hE I ht Z hZ back j
  let g := fun t=>((max I.d ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖)^3)⁻¹
  have hg : ContinuousOn g (Icc I.a I.b) := by
    unfold g
    apply ContinuousOn.inv₀ ((continuousOn_const.sup' (hri.fst.sub hrj.fst).norm).pow 3)
    intro t ht
    exact pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne'
  have hf : ContinuousOn (fun t=>charge N*‖K ((Z t i).1-(Z t j).1)-K ((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖) (Icc I.a I.b) :=
    continuousOn_const.mul (((hK.comp_continuousOn (hi.fst.sub hj.fst)).sub (hK.comp_continuousOn (hri.fst.sub hrj.fst))).norm)
  have hq : 0≤charge N := by unfold charge; positivity
  unfold Step.fdiff
  calc
    _ ≤ ∫ t in I.a..I.b, (charge N*M)*g t :=
      intervalIntegral.integral_mono_on ht.order (hf.intervalIntegrable_of_Icc ht.order)
        ((hg.const_mul _).intervalIntegrable_of_Icc ht.order)
        (fun t ht=> (mul_le_mul_of_nonneg_left (hbound t ht) hq).trans_eq (by ring))
    _ = charge N*M*(∫ t in I.a..I.b,g t) := by rw [intervalIntegral.integral_const_mul]
    _ = _ := by unfold Step.Bker g Step.ref Step.path Env.bar; field_simp

/-- The full kernel and its R-cutoff coincide with the exterior
comparison on an omitted source, up to the cutoff multiplier
secant constant, because the contact graph excludes both visits. -/
theorem pointwise_omitted_pair {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (hd : 0<I.d) (hε : 0<E.ε N) (hed : E.ε N≤I.d/4)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Z : ℝ→Config N) (hZ : E.Solution Z)
    (S₀ : Finset (Fin N)) (δ Λ : ℝ) (m₁ : ℕ) (hList : I.IsContactList E Z δ Λ m₁ S₀)
    (back : Bool) (i j : Fin N) (hi : i∈S₀) (hj : j∉S₀) :
    ∀ t∈Icc I.a I.b,
      let x := (Z t i).1-(Z t j).1
      let y := (I.ref E Z back t i).1-(I.ref E Z back t j).1
      I.d/2≤‖x‖ ∧ I.d/2≤‖y‖ ∧
      outForce χ E.ζ (E.ε N) I.d x=E.K N x ∧ outForce χ E.ζ (E.ε N) I.d y=E.K N y := by
  intro t ht' x y
  have hij : i≠j := fun h=>hj (h ▸ hi)
  have hx : I.d/2≤‖x‖ := by
    by_contra! h
    have hh : (I.graph Z).Adj i j := ⟨hij,Or.inl ⟨t,ht',by change ‖x‖≤I.d; linarith⟩⟩
    exact hj (hList.list.closed i hi (by simp [Step.comp,hh.reachable]))
  have hy : I.d/2≤‖y‖ := by
    by_contra! h
    exact hj (hList.list.closed i hi (hList.visit back i hi j hij.symm ⟨t,ht',h.le⟩))
  have hχx : χ (‖x‖/(I.d/4))=0 := hχ.outer _ ((le_div_iff₀ (by positivity : 0<I.d/4)).2 (by linarith))
  have hχy : χ (‖y‖/(I.d/4))=0 := hχ.outer _ ((le_div_iff₀ (by positivity : 0<I.d/4)).2 (by linarith))
  refine ⟨hx,hy,?_,?_⟩ <;> simp only [xt_out_factor,hχx,hχy,sub_zero,one_smul,Env.K]

end ChaosF.Proofs

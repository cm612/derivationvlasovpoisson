module
public import ChaosF.Section4.Proofs.MissPath
public import ChaosF.Section4.Proofs.RatioGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- If the physical velocity varies little on a step, its free-flight
and Vlasov-step position errors are both small, in either orientation. -/
theorem regular_step_position {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T) (hh : 0<I.h)
    (i : Fin N) (A : ℝ) (hA : 0≤A)
    (hvel : ∀ u∈Icc I.a I.b,∀ v∈Icc I.a I.b,‖(Z u i).2-(Z v i).2‖≤A) :
    ∀ u∈Icc I.a I.b,∀ back,
      ‖(Z u i).1-(I.ref E Z back u i).1‖≤I.h*(A+Cf*I.h) ∧
      ‖(Z u i).1-((Z (I.from' back) i).1+(u-I.from' back) • (Z (I.from' back) i).2)‖≤I.h*A := by
  intro u hu back
  let s := I.from' back
  let F := fun v => (Z v i).1-((Z s i).1+(v-s) • (Z s i).2)
  let Q := fun v => (Z v i).1-(I.ref E Z back v i).1
  have hs := miss_from_mem ht back
  have hwin := miss_padded hE ht
  have hZder (v : ℝ) : HasDerivAt (fun v=> (Z v i).1) (Z v i).2 v := by
    have hZder' : HasDerivAt (fun v=>Z v i) (newtonField E.ζ E.β (Z v) i) v :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) i).hasFDerivAt.comp_hasDerivAt v (hZ.2 v)
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v hZder'
  have hFd (v : ℝ) (_ : v∈Icc I.a I.b) : HasDerivWithinAt F ((Z v i).2-(Z s i).2) (Icc I.a I.b) v := by
    apply HasDerivAt.hasDerivWithinAt
    unfold F
    exact (hZder v).sub (by simpa using (((hasDerivAt_id v).sub_const s).smul_const (Z s i).2).const_add (Z s i).1)
  have hQd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivWithinAt Q ((Z v i).2-(I.ref E Z back v i).2) (Icc I.a I.b) v :=
    ((hZder v).sub ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) (Z s i)))).hasDerivWithinAt
  have hQv (v : ℝ) (hv : v∈Icc I.a I.b) : ‖(Z v i).2-(I.ref E Z back v i).2‖≤A+Cf*I.h := by
    have hs' : s∈Icc I.a (I.a+(I.b-I.a)) := by simpa using hs
    have hv' : v∈Icc I.a (I.a+(I.b-I.a)) := by simpa using hv
    have hw' : Icc I.a (I.a+(I.b-I.a))⊆paddedWindow E.T pad := by simpa using hwin
    have h := coarse_abs_velocity_drift hE.data hE.flow hs' hw' (Z s i) v hv'
    have heq : (Z v i).2-(I.ref E Z back v i).2=((Z v i).2-(Z s i).2)-((I.ref E Z back v i).2-(Z s i).2) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (hvel v hv s hs) (h.trans (mul_le_mul_of_nonneg_left ht.length hE.data.C_pos.le)))
  have hLag : |u-s|≤I.h := by
    exact abs_le.mpr ⟨by linarith [hu.1,hs.2,ht.length],by linarith [hu.2,hs.1,ht.length]⟩
  have hF := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hFd (fun v hv=>hvel v hv s hs) hs hu
  have hQ := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hQd hQv hs hu
  have hself := hE.flow.self s (hwin hs) (Z s i)
  have hF0 : F s=0 := by simp [F]
  have hQ0 : Q s=0 := by unfold Q Step.ref Env.bar; rw [hself,sub_self]
  rw [hF0,sub_zero,Real.norm_eq_abs] at hF
  rw [hQ0,sub_zero,Real.norm_eq_abs] at hQ
  exact ⟨hQ.trans ((mul_le_mul_of_nonneg_left hLag (by have := hE.data.C_pos; positivity)).trans_eq (mul_comm _ _)),
    hF.trans ((mul_le_mul_of_nonneg_left hLag hA).trans_eq (mul_comm _ _))⟩
end ChaosF.Proofs

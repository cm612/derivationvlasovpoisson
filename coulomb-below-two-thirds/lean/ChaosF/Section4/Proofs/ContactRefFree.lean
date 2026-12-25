module
public import ChaosF.Section4.Proofs.RegularStepPosition

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

/-- The Vlasov reference path from any mark, including an omitted label,
stays within Cf h² of its free flight in either direction. -/
theorem contact_ref_free {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0<I.h) (back : Bool) (i : Fin N)
    (u : ℝ) (hu : u∈Icc I.a I.b) :
    ‖(I.ref E Z back u i).1-((Z (I.from' back) i).1+(u-I.from' back)•(Z (I.from' back) i).2)‖≤Cf*I.h^2 := by
  let s := I.from' back
  let F := fun v=> (I.ref E Z back v i).1-((Z s i).1+(v-s)•(Z s i).2)
  have hs := miss_from_mem ht back
  have hwin := miss_padded hE ht
  have hFd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivWithinAt F ((I.ref E Z back v i).2-(Z s i).2) (Icc I.a I.b) v := by
    apply HasDerivAt.hasDerivWithinAt
    unfold F
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
      (hE.flow.deriv s (hwin hs) v (hwin hv) (Z s i))).sub
        (by simpa using (((hasDerivAt_id v).sub_const s).smul_const (Z s i).2).const_add (Z s i).1)
  have hvBound (v : ℝ) (hv : v∈Icc I.a I.b) : ‖(I.ref E Z back v i).2-(Z s i).2‖≤Cf*I.h := by
    have hs' : s∈Icc I.a (I.a+(I.b-I.a)) := by simpa using hs
    have hv' : v∈Icc I.a (I.a+(I.b-I.a)) := by simpa using hv
    have hw' : Icc I.a (I.a+(I.b-I.a))⊆paddedWindow E.T pad := by simpa using hwin
    exact (coarse_abs_velocity_drift hE.data hE.flow hs' hw' (Z s i) v hv').trans
      (mul_le_mul_of_nonneg_left ht.length hE.data.C_pos.le)
  have hLag : |u-s|≤I.h := abs_le.mpr ⟨by linarith [hu.1,hs.2,ht.length],by linarith [hu.2,hs.1,ht.length]⟩
  have hF := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hFd hvBound hs hu
  have hself := hE.flow.self s (hwin hs) (Z s i)
  have hF0 : F s=0 := by unfold F Step.ref Env.bar; rw [hself]; simp
  rw [hF0,sub_zero,Real.norm_eq_abs] at hF
  exact hF.trans ((mul_le_mul_of_nonneg_left hLag (mul_nonneg hE.data.C_pos.le hh.le)).trans_eq (by ring))
end ChaosF.Proofs

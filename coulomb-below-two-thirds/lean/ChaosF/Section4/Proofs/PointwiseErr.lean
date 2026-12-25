module
public import ChaosF.Section4.Proofs.PointwiseDev

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
set_option maxHeartbeats 600000 in
/-- The exact difference of the physical and reference impulses
leaves only the force differences; no force bound is needed. -/
theorem pointwise_err {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (back : Bool) (i : Fin N) :
    I.err E Z back i≤∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := by
  classical
  let a := I.from' back
  let b := I.to' back
  let s := univ.erase i
  let P := fun k u=>charge N • E.K N ((Z u i).1-(Z u k).1)
  let R := fun k u=>charge N • E.K N ((I.ref E Z back u i).1-(I.ref E Z back u k).1)
  let F := fun u=>ChaosF.E E.f u (I.ref E Z back u i).1
  let G := fun (_k : Fin N) u=>((N:ℝ)-1)⁻¹ • F u
  have hst : uIcc a b=Icc I.a I.b := by cases back <;> simp [a,b,Step.from',Step.to',uIcc_comm I.b I.a,uIcc_of_le hI.order]
  have hP (k : Fin N) : ContinuousOn (P k) (uIcc a b) := by
    rw [hst]; exact (show ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) from continuousOn_const).smul (pointwise_pair_cont hE hN I hI Z hZ back i k).1
  have hR (k : Fin N) : ContinuousOn (R k) (uIcc a b) := by
    rw [hst]; exact (show ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) from continuousOn_const).smul (pointwise_pair_cont hE hN I hI Z hZ back i k).2
  have hF : ContinuousOn F (uIcc a b) := by rw [hst]; exact pointwise_field_cont hE I hI back Z i
  have hG (k : Fin N) : ContinuousOn (G k) (uIcc a b) := (show ContinuousOn (fun _ : ℝ=>((N:ℝ)-1)⁻¹) (uIcc a b) from continuousOn_const).smul hF
  have hNreal : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN' : (N:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr hNreal)
  have hsum (u : ℝ) : (∑ k∈s,G k u)=F u := by
    unfold s G
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub (by omega : 1≤N),Nat.cast_one,smul_smul,mul_inv_cancel₀ hN',one_smul]
  have hdev := pointwise_dev_identity hE hN I hI hh Z hZ back i
  have heq : I.dev E Z back b i = impulseVec I.h a b (fun u=>∑ k∈s,(P k u-G k u)) := by
    rw [hdev]
    apply congrArg (impulseVec I.h a b)
    funext u
    rw [sum_sub_distrib,hsum]
  have hPsubG (k : Fin N) : ContinuousOn (fun u=>P k u-G k u) (uIcc a b) := (hP k).sub (hG k)
  have hRsubG (k : Fin N) : ContinuousOn (fun u=>R k u-G k u) (uIcc a b) := (hR k).sub (hG k)
  have hErr : I.err E Z back i=‖∑ k∈s,impulseVec I.h a b (fun u=>P k u-R k u)‖ := by
    unfold Step.err
    change ‖I.dev E Z back b i-∑ k∈s,impulseVec I.h a b (fun u=>R k u-G k u)‖=_
    rw [heq,pointwise_impulse_sum s I.h a b _ (fun k _=>hPsubG k),← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [pointwise_impulse_sub _ _ _ _ _ (hP k) (hG k),pointwise_impulse_sub _ _ _ _ _ (hR k) (hG k),
      pointwise_impulse_sub _ _ _ _ _ (hP k) (hR k)]
    abel
  rw [hErr]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro k _
  have hC : ContinuousOn (fun u=>P k u-R k u) (Icc I.a I.b) := by rw [← hst]; exact (hP k).sub (hR k)
  have hbound := pointwise_impulse_norm I.a I.b I.h hI.order hh hI.length back _ hC
  refine hbound.trans_eq ?_
  unfold Step.fdiff
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [P,R]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (show 0≤charge N by unfold charge; positivity)]

theorem err_le_fdiff_proof (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ Z : ℝ → Config N, E.Solution Z → ∀ back i,
    I.err E Z back i ≤ 2 * ∑ k ∈ Finset.univ.erase i, I.fdiff E Z (E.K N) back i k := by
  refine ⟨2,?_⟩
  intro E hE hET N _ hN I hs hI Z hZ back i
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<I.h := by
    rcases hs with h|h|h <;> rw [h.1] <;> exact Real.rpow_pos_of_pos hn _
  have hI' : I.InTime E.T := hET ▸ hI
  have he := pointwise_err hE hN I hI' hh Z hZ back i
  have h0 : 0≤∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := by
    apply sum_nonneg
    intro k _
    unfold Step.fdiff
    exact intervalIntegral.integral_nonneg hI.order (fun u _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _))
  linarith
end ChaosF.Proofs

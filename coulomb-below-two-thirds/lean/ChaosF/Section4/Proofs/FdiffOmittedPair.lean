module
public import ChaosF.Section4.Proofs.FdiffOmittedKernel
public import ChaosF.Section4.Proofs.SquareExteriorPair
public import ChaosF.Section4.Proofs.PointwiseContinuity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_omitted_pair {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hN : 2≤N) (hd : 0<I.d) (he : 0<E.ε N) (hed : E.ε N≤I.d/16)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 1≤C)
    (hsec : ∀ R : ℝ,0<R → ∀ x y : Pos,0<‖x‖ → 0<‖y‖ →
      ‖radialForce χ (CoulombCutoff.coulombKernel 1) R x-radialForce χ (CoulombCutoff.coulombKernel 1) R y‖≤
        C*‖CoulombCutoff.coulombKernel 1 x-CoulombCutoff.coulombKernel 1 y‖)
    (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ) (hl : I.IsContactList E Z δ Λ m₁ S)
    (back : Bool) (i j : Fin N) (hi : i∈S) (hj : j∉S)
    (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) :
    I.fdiff E Z K back i j≤C*I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j := by
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let X := fun u => (Z u i).1-(Z u j).1
  let Y := fun u => (I.ref E Z back u i).1-(I.ref E Z back u j).1
  have hij : i≠j := fun h=>hj (h ▸ hi)
  have hXfar (t : ℝ) (ht₁ : t∈Icc I.a I.b) : I.d/2≤‖X t‖ := by
    by_contra! hn
    have hAdj : (I.graph Z).Adj i j := ⟨hij,Or.inl ⟨t,ht₁,by unfold X at hn; linarith⟩⟩
    have hjc : j∈I.comp Z i := by simp [Step.comp,hAdj.reachable]
    exact hj (hl.list.closed i hi hjc)
  have hYfar (t : ℝ) (ht₁ : t∈Icc I.a I.b) : I.d/2≤‖Y t‖ := by
    by_contra! hn
    exact hj (hl.list.closed i hi (hl.visit back i hi j hij.symm ⟨t,ht₁,hn.le⟩))
  have hKout_eq (x : Pos) (hx : I.d/2≤‖x‖) : Kout x=CoulombCutoff.coulombKernel 1 x := by
    unfold Kout
    rw [xt_out_eq hχ hE.cut he hed hd hx,xt_K_eq]
  have hKernel (x : Pos) (hx : I.d/2≤‖x‖) : E.K N x=CoulombCutoff.coulombKernel 1 x := by
    unfold Env.K
    rw [xt_coreForce_far hE.cut he (by linarith),xt_K_eq]
  have hnearK (x : Pos) (hx : I.d/2≤‖x‖) : nearK E χ N x=radialForce χ (CoulombCutoff.coulombKernel 1) (scTau N) x := by
    unfold nearK radialForce
    rw [hKernel x hx]
  have hpoint (t : ℝ) (ht₁ : t∈Icc I.a I.b) : ‖K (X t)-K (Y t)‖≤C*‖Kout (X t)-Kout (Y t)‖ := by
    rw [hKout_eq _ (hXfar t ht₁),hKout_eq _ (hYfar t ht₁)]
    rcases hK with hK|hK
    · subst K
      rw [hKernel _ (hXfar t ht₁),hKernel _ (hYfar t ht₁)]
      exact le_mul_of_one_le_left (norm_nonneg _) hC
    · have hK' : K=nearK E χ N := by simpa using hK
      subst K
      rw [hnearK _ (hXfar t ht₁),hnearK _ (hYfar t ht₁)]
      have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      have hτ : 0<scTau N := by unfold scTau powScale; positivity
      exact hsec _ hτ _ _ ((half_pos hd).trans_le (hXfar t ht₁)) ((half_pos hd).trans_le (hYfar t ht₁))
  have hphys (k : Fin N) : ContinuousOn (fun u=>Z u k) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) k).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hXc : ContinuousOn X (Icc I.a I.b) := (hphys i).fst.sub (hphys j).fst
  have hYc : ContinuousOn Y (Icc I.a I.b) := (href i).fst.sub (href j).fst
  have hOut : Continuous Kout := miss_out_cont χ E.ζ hχ hE.cut _ _ he hd
  have hKc : Continuous K := by
    have hcore : Continuous (E.K N) := pointwise_core_cont hE.cut he
    rcases hK with hK|hK
    · subst K; exact hcore
    · have hK' : K=nearK E χ N := by simpa using hK
      subst K
      exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore
  have hc (G : Pos→Pos) (hG : Continuous G) : ContinuousOn (fun u=>charge N*‖G (X u)-G (Y u)‖) (Icc I.a I.b) :=
    continuousOn_const.mul ((hG.continuousOn.comp hXc (mapsTo_univ _ _)).sub (hG.continuousOn.comp hYc (mapsTo_univ _ _))).norm
  change (∫ u in I.a..I.b,charge N*‖K (X u)-K (Y u)‖)≤C*(∫ u in I.a..I.b,charge N*‖Kout (X u)-Kout (Y u)‖)
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.order ((hc K hKc).intervalIntegrable_of_Icc ht.order)
    (((hc Kout hOut).const_mul C).intervalIntegrable_of_Icc ht.order) ?_
  intro u hu
  exact (mul_le_mul_of_nonneg_left (hpoint u hu) (by unfold charge; positivity)).trans_eq (by ring)

theorem fdiff_omitted_row {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hN : 2≤N) (hd : 0<I.d) (he : 0<E.ε N) (hed : E.ε N≤I.d/16)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 1≤C)
    (hsec : ∀ R : ℝ,0<R → ∀ x y : Pos,0<‖x‖ → 0<‖y‖ →
      ‖radialForce χ (CoulombCutoff.coulombKernel 1) R x-radialForce χ (CoulombCutoff.coulombKernel 1) R y‖≤
        C*‖CoulombCutoff.coulombKernel 1 x-CoulombCutoff.coulombKernel 1 y‖)
    (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ) (hl : I.IsContactList E Z δ Λ m₁ S)
    (back : Bool) (i : Fin N) (hi : i∈S)
    (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) :
    ∑ j∈Sᶜ.erase i,I.fdiff E Z K back i j≤C*I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i := by
  unfold Step.miss
  rw [mul_sum]
  exact sum_le_sum fun j hj=>fdiff_omitted_pair I E Z hE hZ ht hN hd he hed χ hχ C hC hsec S Λ δ m₁ hl back i j hi (mem_compl.mp (mem_of_mem_erase hj)) K hK
end ChaosF.Proofs

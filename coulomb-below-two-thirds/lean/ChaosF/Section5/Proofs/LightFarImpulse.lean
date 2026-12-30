module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightFarCatalogue
public import ChaosF.Section5.Proofs.LightImpulseMean
public import ChaosF.Section5.Proofs.LightTailEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

noncomputable def lightCompactKernel (χ : ℝ→ℝ) (K : Pos→Pos) (h : ℝ) (x : Pos) : Pos :=
  radialForce χ K 1 x-radialForce χ K h x

/-- The catalogue controls the actual compact exterior impulse,
including the conditional mean correction for removing the self
label. All other sources remain in the row. -/
theorem light_compact_impulse_rows {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T) (hε : 0<E.ε N)
    (hh : 0<I.h) (hh1 : I.h≤1) (back : Bool)
    (J m : ℕ) (hJ : lightFarRadius J<I.h) (hy : ∀ k<J,I.h≤lightFarRadius k)
    (Cs : Fin J→Fin m→Finset Pos) (w : Config N) (i : Fin N) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    let W := fun k : Fin J=>∑ j : Fin m,if InBalls ((10+4*logScale N^2+4*Cf)*lightFarRadius k.val)
      (Cs k j) (w i).1 then aTh N*2^j.val else 0
    (∀ u∈Icc I.a I.b,∀ k : Fin J,
      let U := fun z : Phase=>charge N • lightFarShell χ (E.K N) I.h k.val
        ((E.φ u I.b (w i)).1-(E.φ u I.b z).1)
      ‖∑ j : Fin N,(U (w j)-∫ z,U z ∂μ)‖≤4*aTh N+8*W k)→
    let U := lightKernelImpulse (lightCompactKernel χ (E.K N) I.h) E I back
    ‖∑ j∈univ.erase i,(U (w i) (w j)-∫ z,U (w i) z ∂μ)‖≤
      4*(J:ℝ)*tStar N+8*I.h*(∑ k,W k)+2*charge N/I.h := by
  intro μ W hrow U
  let K := lightCompactKernel χ (E.K N) I.h
  have hq : 0≤charge N := by unfold charge; positivity
  have hK0 := pointwise_core_cont hE.cut hε
  have hrad (r : ℝ) : Continuous (radialForce χ (E.K N) r) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0
  have hK : Continuous K := (hrad 1).sub (hrad I.h)
  have hbW : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have haW : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hbW).1
  have hKcap (x : Pos) : ‖K x‖≤2/I.h^2 := by
    have he : K x=outForce χ E.ζ (E.ε N) (4*I.h) x-outForce χ E.ζ (E.ε N) 4 x := by
      unfold K lightCompactKernel outForce
      rw [show (4*I.h)/4=I.h by ring,show (4:ℝ)/4=1 by norm_num]
      unfold Env.K
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (xt_out_le hχ hE.cut hε (by positivity : 0<4*I.h) x).2
    have h2 := (xt_out_le hχ hE.cut hε (by norm_num : 0<(4:ℝ)) x).2
    have h1' : ‖outForce χ E.ζ (E.ε N) (4*I.h) x‖≤1/I.h^2 := h1.trans_eq (by ring)
    have h2' : ‖outForce χ E.ζ (E.ε N) 4 x‖≤1/I.h^2 := (h2.trans_eq (by norm_num)).trans
      (one_le_div₀ (by positivity) |>.2 (by nlinarith))
    exact (add_le_add h1' h2').trans_eq (by ring)
  let F := fun u z=>charge N • K ((E.φ u I.b (w i)).1-(E.φ u I.b z).1)
  let A := fun u=>∫ z,F u z ∂μ
  rw [light_kernel_centered_sum hE I ht hh K hK (2/I.h^2) (by positivity) hKcap back (w i) w (univ.erase i)]
  let Q := 4*(J:ℝ)*aTh N+8*(∑ k,W k)+2*charge N/I.h^2
  have hA0 : 0<aTh N := (inv_pos.mpr (by exact_mod_cast (show 0<N by omega))).trans_le (light_far_scale_floor N (by omega)).2
  have hW0 (k : Fin J) : 0≤W k := by unfold W; apply sum_nonneg; intro j _; split_ifs <;> positivity
  have hWsum : 0≤∑ k : Fin J,W k := sum_nonneg fun k _=>hW0 k
  have hQ : 0≤Q := by unfold Q; positivity
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : ‖∑ j∈univ.erase i,(F u (w j)-A u)‖≤Q := by
    have huW := (ordConnected_Ioo).out haW hbW hu
    let R (k : Fin J) (z : Phase) := charge N • lightFarShell χ (E.K N) I.h k.val
      ((E.φ u I.b (w i)).1-(E.φ u I.b z).1)
    have hRi (k : Fin J) : Integrable (R k) μ := by
      obtain ⟨hm,hcap,_,_⟩ := light_far_shell_moments hχ hE hε hh hbW huW k.val (hy _ k.isLt) (E.φ u I.b (w i)).1
      exact (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ hcap)
    have hsum (z : Phase) : F u z=∑ k : Fin J,R k z := by
      let x := (E.φ u I.b (w i)).1-(E.φ u I.b z).1
      let g := fun k : ℕ=>lightFarShell χ (E.K N) I.h k x
      change charge N • (radialForce χ (E.K N) 1 x-radialForce χ (E.K N) I.h x)=∑ k : Fin J,charge N • g k.val
      rw [←Finset.smul_sum,Fin.sum_univ_eq_sum_range]
      congr 1
      have he := light_far_shell_sum χ (E.K N) I.h hh hh1 J hJ x
      calc
        _ = (E.K N x-radialForce χ (E.K N) I.h x)-(E.K N x-radialForce χ (E.K N) 1 x) := by abel
        _ = _ := by rw [he]; abel
    have hA : A u=∑ k : Fin J,∫ z,R k z ∂μ := by
      unfold A
      simp_rw [hsum]
      exact integral_finsetSum _ (fun k _=>hRi k)
    have hfull : ‖∑ j : Fin N,(F u (w j)-A u)‖≤4*(J:ℝ)*aTh N+8*(∑ k,W k) := by
      simp_rw [hsum,hA,←sum_sub_distrib]
      rw [sum_comm]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ k : Fin J,(4*aTh N+8*W k) := sum_le_sum fun k _=>hrow u hu k
        _ = _ := by rw [sum_add_distrib,←mul_sum]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring_nf; rw [sum_mul]
    have hself : F u (w i)=0 := by unfold F K lightCompactKernel; rw [sub_self]; simp [radialForce,Env.K,coreForce]
    have hm : ‖A u‖≤2*charge N/I.h^2 := by
      unfold A
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) (integrable_const (charge N*(2/I.h^2)))
          (ae_of_all _ fun z=>by change ‖charge N • K ((E.φ u I.b (w i)).1-(E.φ u I.b z).1)‖≤charge N*(2/I.h^2); rw [norm_smul,Real.norm_of_nonneg hq]; exact mul_le_mul_of_nonneg_left (hKcap _) hq)).trans_eq (by simp; ring))
    have he : (∑ j∈univ.erase i,(F u (w j)-A u))=(∑ j : Fin N,(F u (w j)-A u))+A u := by
      have hs := Finset.sum_erase_add (s:=univ) (f:=fun j=>F u (w j)-A u) (mem_univ i)
      rw [hself,zero_sub] at hs
      calc
        _ = ((∑ j∈univ.erase i,(F u (w j)-A u)) + -A u)+A u := by abel
        _ = _ := by rw [hs]
    rw [he]
    exact (norm_add_le _ _).trans (by unfold Q; linarith)
  refine (light_impulse_bound I.a I.b I.h Q ht.order hh ht.length hQ back _ hpoint).trans_eq ?_
  unfold Q
  have hta : I.h*aTh N=tStar N := by rw [hI.1]; unfold aTh; field_simp [(future_step_scales N (by omega)).1.ne']
  calc
    _ = 4*(J:ℝ)*(I.h*aTh N)+8*I.h*(∑ k,W k)+2*charge N/I.h := by field_simp [hh.ne'] <;> ring
    _ = _ := by rw [hta]

end ChaosF.Proofs

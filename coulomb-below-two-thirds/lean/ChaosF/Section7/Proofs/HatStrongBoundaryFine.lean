module
public import ChaosF.Section7.Proofs.HatStrongBoundaryTransfer
public import ChaosF.Section7.Proofs.QDerivativeFinal

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000 in
/-- Uniform ordinary fine inclusion for the small direct partner,
on a hatted coarse survivor. The two numerical margins in
BoundaryScales are independent of the launch configuration. -/
theorem w2_hat_strong_boundary_eventual (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0≤κ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      ∀ (Zh : Config N) (ξ : Fin N→Pos), (∀ k,‖ξ k‖≤1)→
      ∀ S : Finset (Fin N),F.Coarse L.I.a Zh 20 (Cc*logScale N^mc) S→
      ∀ i∈S,∀ j∈S,∀ r ∈ Icc (scRdir N) (scRf N), ∀ z∈Icc (F.E.ε N) (scRho N),
        L.I.pr F.E false (shift Zh ξ i) (shift Zh ξ j)≤r→
        Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j→
        Fine F L false (shift Zh ξ) (ypos F L false (shift Zh ξ)) (κ+1) z (Icc L.I.b L.T') i j := by
  obtain ⟨D,hD,N₁,H⟩ := q_derivatives_proof P hP χ hχ Bs T pad Cf cf 20 le_rfl Cc mc Cl ml
  let C := 2*D^2
  have hC : 0≤C := by unfold C; positivity
  obtain ⟨N₂,hsc⟩ := w2_hat_strong_boundary_scales C κ hC hκ
  obtain ⟨N₃,hbdy⟩ := stg_scale_facts Cf
  refine ⟨N₁+N₂+N₃,?_⟩
  intro F N L hN hF hOut Zh ξ hξ S hS i hi j hj r hr z hz hpr hf
  obtain ⟨hpos,hshort⟩ := hsc N (by omega) hF.two F.E.β hF.env.beta L hOut.2.1
  obtain ⟨hCf,hRτ,hRh⟩ := hbdy N L.I.h (by omega) (le_of_eq hOut.2.1.1)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide) hF.two)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N from le_trans (by decide) hF.two)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hT : 0≤T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hgz : gz (-1) N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hjets (hm : F.mult L.I.a (shift Zh ξ) i j≠0) (t : ℝ) (ht : t∈Icc L.I.b L.T') :
      ‖Qhat F L χ Zh (shift Zh ξ) i j t‖≤C*(scTau N*T0 L) ∧
      ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖≤C*T0 L := by
    have hm' : 0<F.mult L.I.a (shift Zh ξ) i j :=
      lt_of_le_of_ne (cap_mult_unit L.I.a _ (hF.prof.symm ▸ hP) i j).1 (Ne.symm hm)
    have hm'' : 0<F.mult L.I.a (shift Zh ξ) j i := by rwa [cap_mult_symm]
    obtain ⟨hd,hjet,hv⟩ := H F N L (by omega) hF hOut Zh S hS i hi j hj hf.1 ξ hξ hm' ξ hξ t ht
    have hd' := (H F N L (by omega) hF hOut Zh S hS j hj i hi hf.1.symm ξ hξ hm'' ξ hξ t ht).1
    have hpair : D*(dprime F L χ Zh i j+dprime F L χ Zh j i)≤C*(scTau N*T0 L) := by
      have H := mul_le_mul_of_nonneg_left (add_le_add hd hd') hD.le
      have h' := mul_le_mul_of_nonneg_right hgz (mul_nonneg hτ.le hT)
      unfold C
      nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : 0≤2*D^2)]
    have H₀ := hjet 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at H₀
    simp only [Function.update_eq_self] at H₀
    refine ⟨H₀.trans hpair,?_⟩
    apply le_of_mul_le_mul_left _ hτ
    exact (hv.trans hpair).trans_eq (by ring)
  exact w2_hat_strong_boundary_transfer F L χ Zh ξ P Bs T pad Cf cf κ z C r hr.1 hF hOut.1 hκ hz.1 hC
    hCf hRτ hRh (le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 (by positivity)) (div_nonneg (Real.rpow_nonneg hn.le _) (by norm_num))) (mul_nonneg hC hT)) hshort) i j hpr
    (fun hm t ht=>((hjets hm t ht).1.trans hpos).trans hr.1)
    (fun hm t ht=>(hjets hm t ht).2) hf

end ChaosF.Proofs

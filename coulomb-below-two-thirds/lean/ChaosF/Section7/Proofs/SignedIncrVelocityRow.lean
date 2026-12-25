module
public import ChaosF.Section7.Proofs.SignedIncrShiftRows

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Velocity impulse paired with the position shift `shiftQ`. -/
noncomputable def signedIncrShiftVel {F : Pred} {N : ℕ} (L : Restart N)
    (U : Fin N → ℝ → Pos) (Z : Config N) (i j : Fin N) (t : ℝ) : Pos :=
  charge N • ∑ k ∈ (Finset.univ.erase i).erase j, ∫ u in L.I.b..t,
    F.KR ((F.rel L.I.a Z i k u).1+U i u-U k u)-F.KR (F.rel L.I.a Z i k u).1

/-- The time derivative budget keeps the same endpoint-specific coarse row. -/
theorem signed_incr_shift_velocity_row {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (Zh Z : Config N) (i j : Fin N) (t C B : ℝ) (hC : 0≤C) (hB : 0≤B)
    (ht : t ∈ Icc L.I.b L.T') (hR : 0 < scRf N)
    (hU : ∀ k u, u∈Icc L.I.b t →
      ‖Uhat F L χ Zh Z k u‖ ≤ C*scTau N*‖Jhat F L χ Zh k‖)
    (hc : ∀ k, ContinuousOn (Uhat F L χ Zh Z k) (Icc L.I.b t))
    (hclose : ∀ k ∈ (Finset.univ.erase i).erase j, ∀ u ∈ Icc L.I.b t,
      ‖(F.rel L.I.a Z i k u).1-(F.rel L.I.a Zh i k u).1‖ ≤ B*scRf N ∧
      ‖(F.rel L.I.a Z i k u).1+Uhat F L χ Zh Z i u-Uhat F L χ Zh Z k u-
        (F.rel L.I.a Zh i k u).1‖ ≤ B*scRf N)
    (huncap : ∀ k ∈ (Finset.univ.erase i).erase j, F.Bw L.I.a Zh (Icc L.I.b L.T') i k ≤ 1) :
    scTau N*‖signedIncrShiftVel (F:=F) L (Uhat F L χ Zh Z) Z i j t‖ ≤
      ((1+B)^3*max 0 (Bs 1)*C)*dprime F L χ Zh i j := by
  let U := Uhat F L χ Zh Z
  let v (k : Fin N) := ‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖
  let S := Icc L.I.b t
  let J := Icc L.I.b L.T'
  let W (k : Fin N) (u : ℝ) := ((scRf N+‖(F.rel L.I.a Zh i k u).1‖)^3)⁻¹
  let K := (1+B)^3*max 0 (Bs 1)*C
  let δ := scTau N
  let I := (Finset.univ.erase i).erase j
  have hK : 0≤K := by unfold K; positivity
  have hδ : 0≤δ := by unfold δ scTau powScale; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hSJ : S ⊆ J := Icc_subset_Icc le_rfl ht.2
  have hSF := hSJ.trans (signed_suffix_subset hL)
  have hsα : L.I.a ∈ Icc 0 F.E.T :=
    ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have htc (k : Fin N) : ContinuousOn (fun u => (F.rel L.I.a Z i k u).1) S := by
    exact (((pi_path_cont L.I.a Z pad Cf cf h.env hsα h.ok.start h.ok.stop i).sub
      (pi_path_cont L.I.a Z pad Cf cf h.env hsα h.ok.start h.ok.stop k)).fst).mono hSF
  have hInt (k : Fin N) := guard_B_int L.I.a Zh P Bs T pad Cf cf h i k hR
  have hterm (k : Fin N) (hk : k∈I) :
      ‖∫ u in L.I.b..t, (F.KR ((F.rel L.I.a Z i k u).1+U i u-U k u)-F.KR (F.rel L.I.a Z i k u).1)‖ ≤
        K*δ*v k*(∫ u in J,W k u) := by
    let g := fun u => (F.KR ((F.rel L.I.a Z i k u).1+U i u-U k u)-F.KR (F.rel L.I.a Z i k u).1)
    have hg : ContinuousOn g S := by
      exact (h.ok.trunc.smooth.continuous.comp_continuousOn (((htc k).add (hc i)).sub (hc k))).sub
        (h.ok.trunc.smooth.continuous.comp_continuousOn (htc k))
    have hW (u : ℝ) : 0≤W k u := by unfold W; positivity
    have hv : 0≤v k := by unfold v; positivity
    have hg' (u : ℝ) (hu : u∈S) : ‖g u‖ ≤ (K*δ*v k)*W k u := by
      let x := (F.rel L.I.a Z i k u).1
      let y := x+U i u-U k u
      have hp := hclose k hk u hu
      have hd := signed_incr_trunc_difference (scRf N) B h.ok.trunc hR hB
        (F.rel L.I.a Zh i k u).1 y x hp.2 hp.1
      have hsize : ‖y-x‖ ≤ C*δ*v k := by
        have he : y-x=U i u-U k u := by unfold y; abel
        rw [he]
        exact (norm_sub_le _ _).trans ((add_le_add (hU i u hu) (hU k u hu)).trans_eq
          (by unfold δ v; ring))
      unfold g
      exact hd.trans ((mul_le_mul_of_nonneg_left hsize (by positivity)).trans_eq
        (by unfold K; ring))
    rw [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
    change ‖∫ u in S,g u‖ ≤ _
    have hwJ : IntegrableOn (W k) J := (hInt k).mono_set (signed_suffix_subset hL)
    calc
      _ ≤ ∫ u in S, ‖g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in S, (K*δ*v k)*W k u := setIntegral_mono_on hg.norm.integrableOn_Icc
        (((hwJ.mono_set hSJ)).const_mul _) measurableSet_Icc hg'
      _ ≤ ∫ u in J, (K*δ*v k)*W k u := setIntegral_mono_set (hwJ.const_mul _)
        (ae_of_all _ fun u => by positivity) (ae_of_all _ fun u hu => hSJ hu)
      _ = _ := integral_const_mul _ _
  unfold signedIncrShiftVel
  rw [norm_smul,Real.norm_of_nonneg hq]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk => hterm k hk)) hq) hδ).trans_eq
  unfold dprime
  change δ*(charge N*(∑ k∈I,K*δ*v k*(∫ u in J,W k u))) =
    K*(δ*(∑ k∈I,Hw F L Zh i k*v k))
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Hw,min_eq_right (huncap k hk)]
  unfold Pred.Bw δ W J
  ring

end ChaosF.S7

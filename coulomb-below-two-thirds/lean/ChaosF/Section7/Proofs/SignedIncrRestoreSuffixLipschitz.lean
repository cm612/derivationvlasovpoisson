module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSuffixTerm

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Changing every offset at once costs the *sum* of the coarse row,
rather than the number of offsets. The first derivative of the truncated
force suffices for this estimate. -/
theorem signed_restore_suffix_lipschitz_row {F : Pred} {N : ℕ}
    (L : Restart N) (χ : ℝ → ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (ho : L.Outer)
    (Zh Z Z' : Config N) (i j : Fin N) (t B V : ℝ)
    (ht : t ∈ Icc L.I.b L.T') (hR : 0 < scRf N) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hu : ∀ k, ContinuousOn (Uhat F L χ Zh Z k) (Icc L.I.b t))
    (hu' : ∀ k, ContinuousOn (Uhat F L χ Zh Z' k) (Icc L.I.b t))
    (hclose : ∀ k ∈ (Finset.univ.erase i).erase j, ∀ u ∈ Icc L.I.b t,
      let X := (F.rel L.I.a Zh i k u).1
      let x := (F.rel L.I.a Z i k u).1
      let y := (F.rel L.I.a Z' i k u).1
      let x' := x+Uhat F L χ Zh Z i u-Uhat F L χ Zh Z k u
      let y' := y+Uhat F L χ Zh Z' i u-Uhat F L χ Zh Z' k u
      ‖x-X‖ ≤ B*scRf N ∧ ‖y-X‖ ≤ B*scRf N ∧
        ‖x'-X‖ ≤ B*scRf N ∧ ‖y'-X‖ ≤ B*scRf N ∧
        ‖x-y‖+‖x'-y'‖ ≤ V) :
    ‖shiftQ F L (Uhat F L χ Zh Z) Z i j t-shiftQ F L (Uhat F L χ Zh Z') Z' i j t‖ ≤
      ((1+B)^3*max 0 (Bs 1))*V*
        (∑ k ∈ (Finset.univ.erase i).erase j,F.Bw L.I.a Zh (Icc L.I.b L.T') i k) := by
  let s := L.I.a
  let S := Icc L.I.b t
  let J := Icc L.I.b L.T'
  let U := Uhat F L χ Zh Z
  let U' := Uhat F L χ Zh Z'
  let K := (1+B)^3*max 0 (Bs 1)
  let a (Z : Config N) (U : Fin N → ℝ → Pos) (k : Fin N) (u : ℝ) :=
    (t-u) • (F.KR ((F.rel s Z i k u).1+U i u-U k u)-F.KR (F.rel s Z i k u).1)
  let w (k : Fin N) (u : ℝ) := ((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹
  have hS : S ⊆ J := Icc_subset_Icc le_rfl ht.2
  have hF := hS.trans (signed_suffix_subset hL)
  have ha : s ∈ Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have htime u (hu : u ∈ S) : 0 ≤ t-u ∧ t-u ≤ scTau N := by
    have hℓ := hL.suffix_len
    rw [ho.2.2.1] at hℓ
    exact ⟨sub_nonneg.mpr hu.2,by linarith only [ht.2,hu.1,hℓ,hL.order]⟩
  have hc (Z₀ : Config N) (k : Fin N) : ContinuousOn (fun u => (F.rel s Z₀ i k u).1) S :=
    (((pi_path_cont s Z₀ pad Cf cf h.env ha h.ok.start h.ok.stop i).sub
      (pi_path_cont s Z₀ pad Cf cf h.env ha h.ok.start h.ok.stop k)).fst).mono hF
  have hac (Z₀ : Config N) (U₀ : Fin N → ℝ → Pos)
      (hU₀ : ∀ k, ContinuousOn (U₀ k) S) (k : Fin N) : ContinuousOn (a Z₀ U₀ k) S :=
    (continuousOn_const.sub continuousOn_id).smul
      ((h.ok.trunc.smooth.continuous.comp_continuousOn (((hc Z₀ k).add (hU₀ i)).sub (hU₀ k))).sub
        (h.ok.trunc.smooth.continuous.comp_continuousOn (hc Z₀ k)))
  have hterm (k : Fin N) (hk : k ∈ (Finset.univ.erase i).erase j) :
      ‖(∫ u in L.I.b..t,a Z U k u)-(∫ u in L.I.b..t,a Z' U' k u)‖ ≤
        (K*V*scTau N)*(∫ u in J,w k u) := by
    let g := fun u => a Z U k u-a Z' U' k u
    have hgc : ContinuousOn g S := (hac Z U hu k).sub (hac Z' U' hu' k)
    have hb (u : ℝ) (hut : u ∈ S) : ‖g u‖ ≤ (K*V*scTau N)*w k u := by
      let X := (F.rel s Zh i k u).1
      let x := (F.rel s Z i k u).1
      let y := (F.rel s Z' i k u).1
      let x' := x+U i u-U k u
      let y' := y+U' i u-U' k u
      obtain ⟨hx,hy,hx',hy',hvar⟩ := hclose k hk u hut
      have ha := signed_incr_trunc_difference (scRf N) B h.ok.trunc hR hB X x y hx hy
      have hb := signed_incr_trunc_difference (scRf N) B h.ok.trunc hR hB X x' y' hx' hy'
      have he : g u=(t-u) • ((F.KR x'-F.KR y')-(F.KR x-F.KR y)) := by
        change (t-u) • (F.KR x'-F.KR x)-(t-u) • (F.KR y'-F.KR y)=_
        rw [←smul_sub]
        congr 1
        abel
      rw [he,norm_smul,Real.norm_of_nonneg (htime u hut).1]
      have hw : 0 ≤ w k u := by unfold w; positivity
      have hh : ‖(F.KR x'-F.KR y')-(F.KR x-F.KR y)‖ ≤ K*w k u*V := by
        refine ((norm_sub_le _ _).trans (add_le_add hb ha)).trans ?_
        change K*w k u*‖x'-y'‖+K*w k u*‖x-y‖ ≤ _
        rw [←mul_add,add_comm ‖x'-y'‖]
        exact mul_le_mul_of_nonneg_left hvar (mul_nonneg hK hw)
      exact (mul_le_mul (htime u hut).2 hh (norm_nonneg _) hτ).trans_eq (by ring)
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
      ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc]
    change (‖(∫ u in S,a Z U k u)-(∫ u in S,a Z' U' k u)‖) ≤ _
    rw [←integral_sub (hac Z U hu k).integrableOn_Icc (hac Z' U' hu' k).integrableOn_Icc]
    have hInt : IntegrableOn (w k) J := (guard_B_int s Zh P Bs T pad Cf cf h i k hR).mono_set (signed_suffix_subset hL)
    change ‖∫ u in S,g u‖ ≤ _
    calc
      _ ≤ ∫ u in S,‖g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in S,(K*V*scTau N)*w k u :=
        setIntegral_mono_on hgc.norm.integrableOn_Icc ((hInt.mono_set hS).const_mul _) measurableSet_Icc hb
      _ ≤ ∫ u in J,(K*V*scTau N)*w k u :=
        setIntegral_mono_set (hInt.const_mul _) (ae_of_all _ fun u => by unfold w; positivity)
          (ae_of_all _ fun _ hu => hS hu)
      _ = _ := integral_const_mul _ _
  unfold shiftQ
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg hq,←Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk => hterm k hk)) hq).trans_eq ?_
  unfold Pred.Bw
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change charge N*((K*V*scTau N)*(∫ u in J,w k u)) =
    K*V*(charge N*scTau N*(∫ u in J,w k u))
  ring

end ChaosF.S7

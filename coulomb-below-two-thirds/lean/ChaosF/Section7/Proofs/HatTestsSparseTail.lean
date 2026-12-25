module

public import ChaosF.Section7.Proofs.HatTestsSparseProbe
public import ChaosF.Section7.Proofs.HatTestsSparseMean
public import ChaosF.Section7.Proofs.HatTestsSparseTransfer
public import ChaosF.Section7.Proofs.HatTestsVisitTail
public import ChaosF.Section7.Proofs.ArrSparseTail

/-! # Factorial bound for sparse translated triples -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_sparse_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ Bc : ℝ) (mc : ℕ) (hκ : 0 < κ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y u : ℝ, scRf N ≤ y → y/scTau N ≤ u → u ≤ 16*logScale N^2 →
      ∀ (A : Finset (Set Phase × Set Phase)) (mass : ℝ), 0 ≤ mass →
      (∀ g ∈ A, MeasurableSet g.2 ∧ RepulsiveChaos.markLaw F.E.f L.I.a g.2 ≤ ENNReal.ofReal mass) →
      (∀ g ∈ A, ∀ Zh ξ (i : Fin N), ‖ξ i‖ ≤ 1 → shift Zh ξ i ∈ g.1 → Zh i ∈ g.2) →
      ∀ k : ℕ,
      let R₀ := (250000/gz 2 N)*(Bc*logScale N^mc)
      let Z := fun q : Config N × (Fin N → Pos) => shift q.1 q.2
      curJointLaw F N L.I.a {q | ∃ M : Fin k → Fin 3 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ g ∈ A, Z q (M e 2) ∈ g.1 ∧
          (∃ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a (Z q) (M e 0) (M e 2) t).1‖ ≤ y ∧
            ‖(F.rel L.I.a (Z q) (M e 0) (M e 2) t).2‖ ≤ u) ∧
          hatRowOK F L R₀ q.1 (M e 0) (M e 1) ∧ spd F L false (Z q) (M e 0) (M e 1) ≤ 4*logScale N^2 ∧
          Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
            if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
            κ z (Icc L.I.b L.T') (M e 0) (M e 1)} ≤
        ENNReal.ofReal ((C*logScale N^10*(A.card:ℝ)*(N:ℝ)^3*scTau N*z^2*
          (scTau N*y^2*min 1 (u^4))*mass)^k / k.factorial) := by
  by_cases hCf : 0 ≤ Cf
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h => False.elim (hCf h.env.data.C_pos.le)⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h => False.elim (hp h.env.data.pad_pos)⟩
  obtain ⟨K,hK,H⟩ := hat_tests_sparse_probe Cf hCf
  obtain ⟨D,Dh,hD,hDh,N₁,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨N₂,h₂⟩ := hat_tests_outer_budgets Cf κ K Bc hCf hκ Bs mc
  obtain ⟨N₃,h₃⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N₄,h₄⟩ := signed_incr_absolute_scales
  let C₁ := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001
  let C₂ := 216*Dh*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
  let C := 1+C₁*C₂^2*20^2*5^4*50000*16*κ^2*Dh
  have hC : 0 < C := by unfold C C₁ C₂; positivity
  refine ⟨C,hC,N₁+N₂+N₃+N₄,?_⟩
  intro F N L hn h Λ hOut z hz y u hy hyu hu A mass hm hAm hReg k R₀ Z
  obtain ⟨hhat,hprob,_,hdom,hcap,hzero,hunit⟩ := hden F N L.I.a (by omega) h
  obtain ⟨hK₀,hrow,hrR,hsmall,hshift,hshiftR,hshiftV,hsize⟩ := h₂ N (by omega) h.two L hOut.2.1
  obtain ⟨_,_,_,hexp,hgeom,hd,hs,_,hRbf,hτ₀,hτpad,hτsmall,hRτ,_,_,_,_,_,_⟩ :=
    h₃ N (by omega) F.E.β h.env.beta
  have hΓ := (h₄ N (by omega) h.two).2.1
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hn₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hτ₁ : scTau N ≤ 1 := by linarith
  have hτs : scTau N ≤ min 1 (pad/2) := le_min hτ₁ hτpad
  let s := L.I.a
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl0 : 0 ≤ l := by linarith
  let U := 2*l^2
  have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hU : scBf N/4 ≤ U := by unfold U; nlinarith [sq_nonneg (l-1)]
  have hUp : 0 < U := by unfold U; nlinarith [sq_nonneg (l-1)]
  have hxR : 2*(κ*z) ≤ scRf N/2 := by nlinarith [hz.2]
  have hUsize := hsize.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by norm_num)) hτ.le)
  let V := ⋃ g ∈ A, g.2
  let v := (A.card:ℝ)*Dh*mass
  have hv : 0 ≤ v := by unfold v; positivity
  have hV : MeasurableSet V := A.measurableSet_biUnion fun g hg => (hAm g hg).1
  have hVmass : F.hatLaw N s V ≤ ENNReal.ofReal v := by
    calc
      _ ≤ ∑ g ∈ A, F.hatLaw N s g.2 := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ A, ENNReal.ofReal Dh * ENNReal.ofReal mass := by
        apply Finset.sum_le_sum
        intro g hg
        refine (hdom _).trans ?_
        rw [Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul' le_rfl (hAm g hg).2
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hDh.le,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        unfold v
        congr 1
        ring
  let E := {w : Fin 3 → Phase | hatCoarsePair F N s U (w 0) (w 1) ∧
        (∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s (w 0) - F.E.φ t s (w 2)).1‖ ≤ 5*y ∧
          ‖(F.E.φ t s (w 0) - F.E.φ t s (w 2)).2‖ ≤ 5*u) ∧ w 2 ∈ V}
  have hE : MeasurableSet E := by
    have H₁ : MeasurableSet ((fun w : Fin 3 → Phase => (w 0,w 1)) ⁻¹'
      {p : Phase × Phase | hatCoarsePair F N s U p.1 p.2}) :=
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (hat_tests_coarse_cylinder_meas s P Bs T pad Cf cf h U)
    have hwin {t : ℝ} (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad := by
      exact ⟨by linarith [ht.1,h.ok.start,h.env.data.pad_pos],by linarith [ht.2,h.ok.stop,h.env.data.pad_pos]⟩
    have H₂ : MeasurableSet ((fun w : Fin 3 → Phase => (w 0,w 2)) ⁻¹'
      {p : Phase × Phase | ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s p.1).1-(F.E.φ t s p.2).1‖ ≤ 5*y ∧
        ‖(F.E.φ t s p.1).2-(F.E.φ t s p.2).2‖ ≤ 5*u}) :=
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)) (arr_tube_hit_meas h.env.flow (hwin h.mem) (fun _ => hwin))
    exact H₁.inter (H₂.inter (measurable_pi_apply 2 hV))
  let v' := ((C₂^2*20^2*5^4*50000*l^2)*(scTau N*scRf N^2*U^4)*
    (scTau N*y^2*min 1 (u^4))) * v
  have hu0 : 0 ≤ u := (div_nonneg (hR.le.trans hy) hτ.le).trans hyu
  have hv' : 0 ≤ v' := by unfold v'; positivity [le_min zero_le_one (pow_nonneg hu0 4)]
  letI := hhat
  have hEmass : (Measure.pi fun _ : Fin 3 => F.hatLaw N s) E ≤ ENNReal.ofReal v' := by
    have hh := hat_tests_sparse_coarse_mean s P Bs T pad Cf cf h hτpad (hτsmall.trans (by norm_num))
      (F.hatLaw N s) Dh hDh.le hdom U y u hUp (hd.trans ((show scBf N/8 ≤ scBf N/4 by linarith).trans hU))
      hUsize (hR.trans_le hy) hyu hu V hV
    refine hh.trans ((mul_le_mul' le_rfl hVmass).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity [le_min zero_le_one (pow_nonneg hu0 4)])]
  let aux (q : Config N × (Fin N → Pos)) (w : Fin 3 → Fin N) :=
    (∃ g ∈ A, Z q (w 2) ∈ g.1) ∧
      (∃ t ∈ Icc F.α F.θ, ‖(F.rel s (Z q) (w 0) (w 2) t).1‖ ≤ y ∧
        ‖(F.rel s (Z q) (w 0) (w 2) t).2‖ ≤ u) ∧ spd F L false (Z q) (w 0) (w 1) ≤ 4*l^2
  have hReg' (q : Config N × (Fin N → Pos)) (w : Fin 3 → Fin N)
      (hq : ∀ i, ‖q.2 i‖ ≤ 1) (haux : aux q w)
      (hrow' : hatRowOK F L R₀ q.1 (w 0) (w 1))
      (hf' : Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
        if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
        1 (κ*z) (Icc L.I.b L.T') (w 0) (w 1)) : (fun j => q.1 (w j)) ∈ E := by
    obtain ⟨⟨g,hg,hw⟩,hnear,hspd⟩ := haux
    have hcut : (fun j => q.1 (w j)) 2 ∈ V := mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,hReg g hg q.1 q.2 _ (hq _) hw⟩⟩
    have hnear' := hat_tests_sparse_transfer s P Bs T pad Cf cf h hexp hτ hτ₁ y u hy hyu q.1 q.2 hq _ _ hnear
    have hf'' := hat_tests_fine_coarse_adj L χ P hP Bs T pad Cf cf h hOut.1 hOut.2.1
      q.1 q.2 hq hexp hR hτ hΓ hshift hshiftR hshiftV (hs.trans (by linarith)) hRbf R₀ 1 (κ*z) hK₀
      zero_le_one (mul_nonneg hκ.le (hε.le.trans hz.1)) (by simpa only [one_mul] using hxR)
      (w 0) (w 1) hrow' hf'
    have hvel := (norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp q.1 q.2 hq (w 0) (w 1)
      F.α ⟨le_rfl,h.mem.1.trans h.mem.2⟩)
    rw [Prod.snd_sub] at hvel
    have hupper : ‖(F.rel s q.1 (w 0) (w 1) F.α).2‖ ≤ 4*U := by
      let A₀ := (F.rel s (Z q) (w 0) (w 1) F.α).2
      let B₀ := (F.rel s q.1 (w 0) (w 1) F.α).2
      have H₀ := norm_sub_le A₀ (A₀-B₀)
      rw [sub_sub_cancel] at H₀
      change ‖A₀‖ ≤ _ at hspd
      change ‖A₀-B₀‖ ≤ _ at hvel
      change ‖B₀‖ ≤ _
      have hr1 : scRf N ≤ 1 := hRτ.trans hτ₁
      unfold U
      nlinarith [sq_nonneg (l-1)]
    have hclose : ∃ t ∈ Icc F.α F.θ, ‖(F.rel s q.1 (w 0) (w 1) t).1‖ ≤ 20*scRf N := by
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hf'' |>.2 with h'|h'
      · exact h'
      · obtain ⟨t,ht,hd⟩ := h'
        exact ⟨t,ht,by simpa only [Pred.rel,Prod.fst_sub,norm_sub_rev] using hd⟩
    exact ⟨⟨hupper,hclose⟩,hnear',hcut⟩
  have H' := H L χ P hP Bs T pad cf hχ h hOut.1 hOut.2.1 hτ hτs hR hRτ hsmall hexp hgeom
    (κ*z) (mul_pos hκ (hε.trans_le hz.1)) hxR hd (hs.trans (by linarith)) hRbf R₀ hK₀ hrow hΓ
    hshift hshiftR hshiftV D hD.le hhat hprob hcap hzero hunit E hE v' hv' hEmass aux hReg' k
  refine (measure_mono (fun q hq => ?_)).trans (H'.trans ?_)
  · obtain ⟨M,hM,he⟩ := hq
    refine ⟨M,hM,fun e => ?_⟩
    obtain ⟨g,hg,hz,hn,hrow,hspd,hfine⟩ := he e
    exact ⟨⟨⟨g,hg,hz⟩,hn,hspd⟩,hrow,by simpa only [Fine,one_mul] using hfine⟩
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    change (N:ℝ)^3*C₁*((κ*z)/scRf N)^2*v' ≤ _
    have he : (N:ℝ)^3*C₁*((κ*z)/scRf N)^2*v' =
        (C₁*C₂^2*20^2*5^4*50000*16*κ^2*Dh)*l^10*A.card*(N:ℝ)^3*scTau N*z^2*
          (scTau N*y^2*min 1 (u^4))*mass := by
      dsimp [U, v, v', l]
      field_simp [hR.ne']
      <;> ring
    rw [he]
    have hle : C₁*C₂^2*20^2*5^4*50000*16*κ^2*Dh ≤ C := le_add_of_nonneg_left zero_le_one
    gcongr

end ChaosF.Proofs

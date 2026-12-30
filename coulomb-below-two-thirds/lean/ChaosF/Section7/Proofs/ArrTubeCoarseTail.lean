module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrTubeMass
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.ArrVisitMean
public import ChaosF.Section7.Proofs.OutSmallBallTail

/-! # Disjoint coarse visits with measurable first-mark restrictions -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem arr_tube_coarse_tail (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      ∀ (A : Finset (Set Phase)) (B : ℝ), 0 ≤ B →
        (∀ U ∈ A, MeasurableSet U ∧
          RepulsiveChaos.markLaw F.E.f (L.I.from' back) U ≤ ENNReal.ofReal B) →
        ∀ t : ℕ,
          productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin t → Fin 2 → Fin N,
            Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ U ∈ A,
              (M e 0 ≠ M e 1 ∧ ∃ u ∈ Icc F.α F.θ,
                ‖(F.rel (L.I.from' back) Z (M e 0) (M e 1) u).1‖ ≤ 20*scRf N) ∧
              Z (M e 0) ∈ U ∧ ‖(F.rel (L.I.from' back) Z (M e 0) (M e 1) F.α).2‖ ≤
                4*logScale N^2} ≤
          ENNReal.ofReal ((C*logScale N^m*(A.card:ℝ)*(N:ℝ)^2*scTau N*(scRf N)^2*B)^t/t.factorial) := by
  obtain ⟨D,hD,N₁,htube⟩ := arr_tube_mass P Bs T pad Cf cf
  obtain ⟨N₂,hscales⟩ := pth_work_scales Cf
  refine ⟨400*D,by positivity,2,N₁+N₂,?_⟩
  intro F N L back hN h A B hB hA t
  let s := L.I.from' back
  let μ := RepulsiveChaos.markLaw F.E.f s
  let l := logScale N
  let U := 8*l^2
  let r := 20*scRf N
  let V := ⋃ E ∈ A, E
  have hl : 1 ≤ l := st_logScale_one h.two
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hsm := (hscales N (by omega) h.two).1
  have hrat : 0 ≤ scRf N/scTau N := by positivity
  have hCf := h.env.data.C_pos
  have hvel : 2*Cf*scTau N ≤ 1 := by linarith
  have hrτ : r / scTau N ≤ 1 := by
    dsimp [r]
    rw [mul_div_assoc]
    linarith [mul_nonneg hCf.le hτ.le]
  have hr' : r ≤ scTau N := (div_le_one hτ).mp hrτ
  have hrU : r/scTau N ≤ U := hrτ.trans (by dsimp [U]; nlinarith only [hl,sq_nonneg (l-1)])
  have hU : U ≤ 16*logScale N^2 := by dsimp [U,l]; nlinarith
  obtain ⟨G,hG,hcover,hGm⟩ := htube F N s (by omega) h r U (by dsimp [r]; positivity) hr' hrU hU
  have hV : MeasurableSet V := A.measurableSet_biUnion fun E hE => (hA E hE).1
  have hVm : μ V ≤ ENNReal.ofReal (A.card*B) := by
    calc
      _ ≤ ∑ E ∈ A, μ E := measure_biUnion_finset_le _ _
      _ ≤ ∑ _E ∈ A, ENNReal.ofReal B := Finset.sum_le_sum fun E hE => (hA E hE).2
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  let X : Set (Fin 2 → Phase) := {w | w 0 ∈ V ∧ (w 0,w 1) ∈ G}
  have hX : MeasurableSet X := (hV.preimage (measurable_pi_apply 0)).inter
    (hG.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s hs).1
  let q := D*l^2*scTau N*r^2
  let p := (400*D)*l^2*(A.card:ℝ)*(N:ℝ)^2*scTau N*(scRf N)^2*B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hP₀ : 0 ≤ p := by dsimp [p]; positivity
  have hslices (x : Phase) : μ {z | (x,z) ∈ G} ≤ ENNReal.ofReal q :=
    (hGm x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hq (min_le_left _ _)))
  have hm := arr_visit_fin_two μ (fun x z => (x,z) ∈ G) _ V hV
    (hG.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))) hslices
  have hXmean : (N:ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => μ) X ≤ ENNReal.ofReal p := by
    refine (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hVm bot_le)) bot_le).trans_eq ?_
    have he : p = (N:ℝ)^2*(q*(A.card*B)) := by dsimp [p,q,r]; ring
    rw [he,ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^2),ENNReal.ofReal_mul hq,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_mono ?_).trans (out_small_tail (by decide : 0 < 2) μ X hX p hP₀ hXmean t)
  rintro Z ⟨M,hM,he⟩
  refine ⟨M,hM,?_⟩
  intro e
  obtain ⟨E,hE,⟨_,u,hu,hpos⟩,hmem,hspd⟩ := he e
  refine ⟨mem_iUnion.mpr ⟨E,mem_iUnion.mpr ⟨hE,hmem⟩⟩,hcover _ _ ⟨u,hu,hpos,?_⟩⟩
  let x := Z (M e 0)
  let y := Z (M e 1)
  let a := (F.E.φ u s x-F.E.φ u s y).2
  let a₀ := (F.E.φ F.α s x-F.E.φ F.α s y).2
  have hd := arr_visit_velocity s P Bs T pad Cf cf h x y u hu
  change ‖a-a₀‖ ≤ 2*Cf*scTau N at hd
  change ‖a₀‖ ≤ 4*l^2 at hspd
  change ‖a‖ ≤ U
  have hh := norm_sub_le (a-a₀) (-a₀)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hh
  exact hh.trans (by dsimp [U]; nlinarith only [hd,hspd,hvel,hl,sq_nonneg (l-1)])

end ChaosF.Proofs

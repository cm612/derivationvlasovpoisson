module

public import ChaosF.Section7.Proofs.SignedDyadicKernel
public import ChaosF.Section7.Proofs.SignedKernelImpulseBound
public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section2.Proofs.ImpEncSum

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Positive dyadic occupation envelope for the smooth near source.
The shell radii are bounded by the splitting radius, even when the
regularization radius lies much further inside. -/
theorem signed_near_shells {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hab : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad)
    (hε : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (y : ℝ) (hy : 2*rr L ≤ y) (K : ℕ) (hK : y/rr L ≤ (2:ℝ)^K) (z z' : Phase) :
    let d := rr L
    let B := fun x => outForce χ F.E.ζ (F.E.ε N) d x-outForce χ F.E.ζ (F.E.ε N) y x
    let R := fun k : ℕ => y/(2:ℝ)^k
    ‖signedKernelImpulse F L B z z'‖ ≤ 100*charge N*∑ k∈Finset.range (K+1),
      (1/(R k)^2)*volume.real {t∈Ioc L.I.a L.I.b |
        ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ R k} := by
  let a := L.I.a
  let b := L.I.b
  let d := rr L
  let q := charge N
  let B := fun x => outForce χ F.E.ζ (F.E.ε N) d x-outForce χ F.E.ζ (F.E.ε N) y x
  let R := fun k : ℕ => y/(2:ℝ)^k
  let c := fun t : ℝ => max a (min t b)
  let D := fun t => ‖(F.E.φ (c t) a z).1-(F.E.φ (c t) a z').1‖
  let A := fun k t => if D t ≤ R k then 1/(R k)^2 else 0
  let I := Finset.range (K+1)
  have hy0 : 0 < y := by linarith
  have hR (k) : 0 < R k := by unfold R; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hqab : a ≤ b := hL.order
  have hce (t) (ht : t∈Icc a b) : c t=t := by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hc (t) : c t ∈ Icc a b := ⟨le_max_left _ _,max_le hqab (min_le_right _ _)⟩
  have hcm : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hφc := visit_flow_continuous_on_clock h.env.flow ha c hcm (fun t => hab (hc t))
  have hcont (w : Phase) : Continuous (fun t => (F.E.φ (c t) a w).1) :=
    (hφc.comp (continuous_const.prodMk continuous_id)).fst
  have hDm : Measurable D := ((hcont z).sub (hcont z')).norm.measurable
  have hAi (k : ℕ) : IntervalIntegrable (A k) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hqab]
    exact ic_intOn_Ioc (Measurable.ite (measurableSet_le hDm measurable_const) measurable_const measurable_const)
      a b (1/(R k)^2) (fun t => by split_ifs <;> simp [abs_of_nonneg (by positivity : 0 ≤ 1/(R k)^2)] <;> positivity)
  have hA0 (k t) : 0 ≤ A k t := by unfold A; split_ifs <;> positivity
  let G := fun t => (100*q)*∑ k∈I, A k t
  have hGi : IntervalIntegrable G volume a b := by
    have he : (fun t => ∑ k∈I, A k t) = ∑ k∈I, A k := by
      funext t; rw [Finset.sum_apply]
    unfold G
    exact (show IntervalIntegrable (fun t => ∑ k∈I, A k t) volume a b from by
      rw [he]; exact IntervalIntegrable.sum I (fun k _ => hAi k)).const_mul _
  have hforce (t : ℝ) (ht : t∈Ioc a b) :
      ‖q • B ((F.E.φ t a z).1-(F.E.φ t a z').1)‖ ≤ G t := by
    let x := (F.E.φ t a z).1-(F.E.φ t a z').1
    have hx : D t = ‖x‖ := by unfold D x; rw [hce t (Ioc_subset_Icc_self ht)]
    have hb := (signed_near_kernel hχ h.env.cut hε hd hy x).2.2
    rw [norm_smul,Real.norm_of_nonneg hq]
    change q*‖B x‖ ≤ G t
    by_cases hxy : ‖x‖ ≤ y/2
    · change ‖B x‖ ≤ _ at hb
      rw [if_pos hxy] at hb
      have hk := signed_dyadic_kernel 2 K d y ‖x‖ hd (by linarith) (norm_nonneg _) (by linarith) hK
      have hg : ∑ k∈I, A k t = ∑ k∈Finset.range (K+1), if ‖x‖ ≤ R k then 1/(R k)^2 else 0 := by
        simp [I,A,hx]
      unfold G
      rw [hg]
      change 1/(d+‖x‖)^2 ≤ (2:ℝ)^2*∑ k∈Finset.range (K+1),
        if ‖x‖ ≤ R k then 1/(R k)^2 else 0 at hk
      calc
        _ ≤ q*(25/(d+‖x‖)^2) := mul_le_mul_of_nonneg_left hb hq
        _ = (25*q)*(1/(d+‖x‖)^2) := by ring
        _ ≤ (25*q)*((2:ℝ)^2*∑ k∈Finset.range (K+1), if ‖x‖ ≤ R k then 1/(R k)^2 else 0) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        _ = _ := by ring
    · change ‖B x‖ ≤ _ at hb
      rw [if_neg hxy] at hb
      exact (mul_nonpos_of_nonneg_of_nonpos hq hb).trans
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hA0 k t))
  refine (signed_kernel_impulse_dominate L B z z' hqab hh hL.len G hGi
    (fun t _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hA0 k t)) hforce).trans_eq ?_
  unfold G
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun k _ => hAi k)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_of_le hqab]
  let S := {t | D t ≤ R k}
  have hSm : MeasurableSet S := measurableSet_le hDm measurable_const
  have he : A k = S.indicator (fun _ => 1/(R k)^2) := by
    funext t
    by_cases ht : D t ≤ R k <;> simp [A,S,ht]
  have hs : Ioc a b ∩ S = {t∈Ioc a b | ‖(F.E.φ t a z).1-(F.E.φ t a z').1‖ ≤ R k} := by
    ext t
    simp only [S,mem_inter_iff,mem_setOf_eq]
    constructor <;> rintro ⟨ht,hdist⟩ <;>
      exact ⟨ht,by simpa [D,hce t (Ioc_subset_Icc_self ht)] using hdist⟩
  rw [he,setIntegral_indicator hSm,hs,setIntegral_const,smul_eq_mul,mul_comm]

end ChaosF.S7

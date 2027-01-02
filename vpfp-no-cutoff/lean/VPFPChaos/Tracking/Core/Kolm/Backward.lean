module

public import VPFPChaos.Tracking.Core.Kolm.Hyps
public import VPFPChaos.Tracking.Core.Kolm.Ftc

/-!
# The backward equation for the Kolmogorov test function (L8)

From the Markov property (L6), the generator expansion (L7), the uniform derivative bounds (L3)
and the joint continuity of the derivatives (L5), the function `s ↦ trkCK_U t s z` has right
derivative `-L_s U(s)(z)` and, by the calculus lemma of `Ftc`, satisfies the backward equation
`∂_s U + L_s U = 0` on `(0,t)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal InnerProductSpace

variable {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}

/-- A one-sided expansion with linear term `c` gives the right derivative within `Ici s`. -/
theorem trkCK_hasDerivWithinAt_of_expansion {u : ℝ → ℝ} {s c : ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x, s ≤ x → x < s + δ → |u x - u s - (x - s) * c| ≤ ε * (x - s)) :
    HasDerivWithinAt u c (Ici s) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds s hδ] with x hx hxs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  have hxs' : s ≤ x := hxs
  have h2 : |x - s| = x - s := abs_of_nonneg (by linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, h2]
  exact hb x hxs' (by linarith [hx.2])

/-- Continuity in the argument `F x` at a fixed time `s`, from the joint continuity (L5). -/
theorem trkCK_Lop_contOn_arg {a b : ℝ} (F : ℝ → Phase → ℝ) (hF2 : ∀ x ∈ Icc a b, ContDiff ℝ 2 (F x))
    (hC : ∀ j : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2)
      (Icc a b ×ˢ univ)) (s : ℝ) (z : Phase) :
    ContinuousOn (fun x => trkCK_Lop E ν s (F x) z) (Icc a b) := by
  have hz : ∀ j : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ j (F x) z) (Icc a b) := fun j =>
    (hC j).comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, mem_univ z⟩)
  have hA : ContinuousOn (fun x => iteratedFDeriv ℝ 1 (F x) z ![(z.2, 0)]) (Icc a b) :=
    (continuous_eval_const (![(z.2, 0)] : Fin 1 → Phase)).comp_continuousOn (hz 1)
  have hB : ContinuousOn (fun x => iteratedFDeriv ℝ 1 (F x) z ![(0, E s z.1)]) (Icc a b) :=
    (continuous_eval_const (![(0, E s z.1)] : Fin 1 → Phase)).comp_continuousOn (hz 1)
  have hC2 : ContinuousOn (fun x => ∑ i, iteratedFDeriv ℝ 2 (F x) z
      ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)]) (Icc a b) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuous_eval_const (![(0, stdOrthonormalBasis ℝ Pos i),
        (0, stdOrthonormalBasis ℝ Pos i)] : Fin 2 → Phase)).comp_continuousOn (hz 2)
  refine ((hA.add hB).add ((continuousOn_const (c := ν)).mul hC2)).congr ?_
  intro x hx
  exact trkCK_Lop_eq E ν s (F x) (hF2 x hx) z

/-- Continuity in the time `s` (with the argument `F s`) on a slab, using the joint continuity of
`E` (L5 and `E` continuous). -/
theorem trkCK_Lop_contOn_diag {a b : ℝ} (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (F : ℝ → Phase → ℝ) (hF2 : ∀ x ∈ Icc a b, ContDiff ℝ 2 (F x))
    (hC : ∀ j : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2)
      (Icc a b ×ˢ univ)) (z : Phase) :
    ContinuousOn (fun s => trkCK_Lop E ν s (F s) z) (Icc a b) := by
  have hz : ∀ j : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ j (F x) z) (Icc a b) := fun j =>
    (hC j).comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, mem_univ z⟩)
  have hEs : ContinuousOn (fun s => E s z.1) (Icc a b) :=
    (hEc.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hpair : ContinuousOn (fun s => (iteratedFDeriv ℝ 1 (F s) z, E s z.1)) (Icc a b) :=
    (hz 1).prodMk hEs
  have hv : Continuous (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Phase) ℝ × Pos =>
      q.1 ![(0, q.2)]) := by
    refine continuous_eval.comp (continuous_fst.prodMk (continuous_pi fun i => ?_))
    fin_cases i
    exact continuous_const.prodMk continuous_snd
  have hA : ContinuousOn (fun s => iteratedFDeriv ℝ 1 (F s) z ![(z.2, 0)]) (Icc a b) :=
    (continuous_eval_const (![(z.2, 0)] : Fin 1 → Phase)).comp_continuousOn (hz 1)
  have hB : ContinuousOn (fun s => iteratedFDeriv ℝ 1 (F s) z ![(0, E s z.1)]) (Icc a b) :=
    hv.comp_continuousOn hpair
  have hC2 : ContinuousOn (fun s => ∑ i, iteratedFDeriv ℝ 2 (F s) z
      ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)]) (Icc a b) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuous_eval_const (![(0, stdOrthonormalBasis ℝ Pos i),
        (0, stdOrthonormalBasis ℝ Pos i)] : Fin 2 → Phase)).comp_continuousOn (hz 2)
  refine ((hA.add hB).add ((continuousOn_const (c := ν)).mul hC2)).congr ?_
  intro s hs
  exact trkCK_Lop_eq E ν s (F s) (hF2 s hs) z

/-- (L8) The backward equation `∂_s U + L_s U = 0` on `(0,t)`, from the Markov property (L6),
the generator expansion (L7), the uniform bounds (L3) and the joint continuity (L5). -/
theorem trkCK_pde_of_hyps {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hField : trkS2_FieldData T C₀ E)
    (hM : trkCK_MarkovProp hField hT hν0 φ a y jc W t) (hG : trkCK_GenProp hField hT hν0 W)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t) (hC : trkCK_ContProp hField hT hν0 φ a y jc W t)
    (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Phase) :
    fderiv ℝ (fun r => trkCK_U hField hT.le hν0 φ a y jc W t r z) s 1
      + trkCK_Lop E ν s (trkCK_U hField hT.le hν0 φ a y jc W t s) z = 0 := by
  unfold trkCK_MarkovProp at hM
  unfold trkCK_GenProp at hG
  unfold trkCK_BoundProp at hB
  unfold trkCK_ContProp at hC
  obtain ⟨K, hK⟩ := hB 3
  set U : ℝ → Phase → ℝ := trkCK_U hField hT.le hν0 φ a y jc W t with hUdef
  have hFD : ∀ r ∈ Icc (0 : ℝ) t, ContDiff ℝ 2 (U r) := fun r hr =>
    (hK r hr).1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num))
  have hu : ContinuousOn (fun r => U r z) (Icc 0 t) := by
    have := (continuous_eval_const (0 : Fin 0 → Phase)).comp_continuousOn
      ((hC 0).comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => mk_mem_prod hr (mem_univ z)))
    exact this.congr fun r _ => by simp [iteratedFDeriv_zero_apply]
  have hψc : ContinuousOn (fun r => trkCK_Lop E ν r (U r) z) (Icc 0 t) :=
    trkCK_Lop_contOn_diag hEc U hFD hC z
  have hdr : ∀ r ∈ Ico (0 : ℝ) t, HasDerivWithinAt (fun q => U q z)
      (-(trkCK_Lop E ν r (U r) z)) (Ici r) r := by
    intro r hr
    have hrI : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.le⟩
    apply trkCK_hasDerivWithinAt_of_expansion
    intro ε hε
    obtain ⟨δ1, hδ1, hL7⟩ := hG (max K 0) (le_max_right _ _) z (ε / 2) (by positivity)
    have hcont : ContinuousWithinAt (fun x => trkCK_Lop E ν r (U x) z) (Icc 0 t) r :=
      (trkCK_Lop_contOn_arg U hFD hC r z).continuousWithinAt hrI
    obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (by positivity)
    have hm1 : min δ2 (t - r) ≤ t - r := min_le_right _ _
    have hm2 : min δ1 (min δ2 (t - r)) ≤ t - r := le_trans (min_le_right _ _) hm1
    refine ⟨min δ1 (min δ2 (t - r)), lt_min hδ1 (lt_min hδ2 (by linarith [hr.2])),
      fun x hrx hxδ => ?_⟩
    rcases eq_or_lt_of_le hrx with hxr | hxr
    · subst hxr
      simp
    · have hxt : x < t := by linarith [hr.2]
      have hxI : x ∈ Icc (0 : ℝ) t := ⟨by linarith [hr.1], hxt.le⟩
      have hδ1' : x - r ≤ δ1 := by linarith [min_le_left δ1 (min δ2 (t - r))]
      have hδ2' : dist x r < δ2 := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left δ2 (t - r), min_le_right δ1 (min δ2 (t - r)),
          min_le_right δ2 (t - r)]
      have hMr : U r z = ∫ w : C(ℝ≥0, Pos), U x (trkS2_flowMap hField hT.le hν0 w r x z) ∂W :=
        hM r x z hr.1 hrx hxt.le htT
      have hK' : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y : Phase,
          ‖iteratedFDeriv ℝ j (U x) y‖ ≤ max K 0 := fun j _ hj y =>
        le_trans ((hK x hxI).2 j hj y) (le_max_left _ _)
      have hK0 : ∀ y : Phase, |U x y| ≤ max K 0 := fun y => by
        have h := (hK x hxI).2 0 (Nat.zero_le _) y
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
        exact le_trans h (le_max_left _ _)
      have hcg : ContDiff ℝ 3 (U x) := by exact_mod_cast (hK x hxI).1
      have hL := hL7 (U x) hcg hK' hK0 r (x - r) hr.1 (sub_pos.mpr hxr) hδ1'
        (by linarith [htT])
      rw [show r + (x - r) = x by ring, ← hMr] at hL
      have H1 := hL
      have H2 : |trkCK_Lop E ν r (U x) z - trkCK_Lop E ν r (U r) z| ≤ ε / 2 := by
        have := hc2 hxI hδ2'
        rw [Real.dist_eq] at this
        exact this.le
      have hxr0 : 0 ≤ x - r := by linarith
      have key : U x z - U r z - (x - r) * -(trkCK_Lop E ν r (U r) z)
          = (x - r) * (trkCK_Lop E ν r (U r) z - trkCK_Lop E ν r (U x) z)
            - (U r z - U x z - (x - r) * trkCK_Lop E ν r (U x) z) := by ring
      rw [key]
      calc _ ≤ |(x - r) * (trkCK_Lop E ν r (U r) z - trkCK_Lop E ν r (U x) z)|
            + |U r z - U x z - (x - r) * trkCK_Lop E ν r (U x) z| := abs_sub _ _
        _ ≤ (x - r) * (ε / 2) + ε / 2 * (x - r) := by
            apply add_le_add
            · rw [abs_mul, abs_of_nonneg hxr0]
              exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact H2) hxr0
            · exact H1
        _ = ε * (x - r) := by ring
  have hd := (trkCK_ftc_right ht0 hu hψc hdr) s hs
  have hfd : fderiv ℝ (fun r => U r z) s 1 = -(trkCK_Lop E ν s (U s) z) := by
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [hfd, neg_add_cancel]

end VPFPChaos.Tracking.Core

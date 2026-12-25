module

public import ChaosF.Section7.Proofs.MkrWorkInt
public import ChaosF.Section7.Proofs.MkrRestore
public import ChaosF.Section6.Proofs.RestorePairGate
public import ChaosF.Section6.Proofs.RestoreCubeVolume
public import ChaosF.Section6.Proofs.RestoreReferenceFine

/-! # Part F, marker block: the majorants of the moved pairs (MkrMajorant, part 1)

* `mkr_pow_le`, `mkr_gz_rho_le`: scale comparisons (`gz 2 N * scRho N ≤ scRf N`).
* `mkr_sum_moved`: the sum over the moved labels is the sum over the moved pairs.
* `mkr_cube_fine`, `mkr_cube_mass`: the absolute majorant `Hc` of the fine kernel and its mass.
* `mkr_coef_bound`: the coefficient on the probe set (from `restore_pair_gate`).
* `mkr_pair_position`: the displacement of the clipped predictor, with the moved labels only.
* `mkr_pair_gate`: `restore_pair_gate` with the displacement of the moved labels.
-/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory Classical
open ChaosF.Proofs
open scoped NNReal ENNReal RealInnerProductSpace
open S6

theorem mkr_pow_le (j₁ j₂ : ℤ) (h : j₁ ≤ j₂) (N : ℕ) (hN : 1 ≤ (N:ℝ)) :
    (N:ℝ)^((j₁:ℝ)*eta) ≤ (N:ℝ)^((j₂:ℝ)*eta) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  have : (j₁:ℝ) ≤ j₂ := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this (by unfold eta; norm_num)

theorem mkr_gz_rho_le (N : ℕ) (hN : 1 ≤ (N:ℝ)) : gz 2 N * scRho N ≤ scRf N := by
  have hpos : (0:ℝ) < N := by linarith
  unfold gz scRho scRf powScale
  rw [← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hN
  unfold eta
  norm_num

theorem mkr_sum_moved {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (C₁ C₂ : Finset (Fin n)) (e : Fin n) (f : Fin N → ℝ) :
    ∑ k ∈ mkrMoved M C₁ C₂ e, f k =
      ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), (f (M d).1 + f (M d).2) := by
  classical
  unfold mkrMoved
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro d _
    exact Finset.sum_pair (fun h' => Sum.inl_ne_inr (hM (by simpa using h')))
  · intro d hd d' hd' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨a1, a2, a3, a4⟩ := mkr_matching_ne hM hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
    rcases hk with hk | hk <;> rcases hk' with hk' | hk'
    · exact a1 (hk.symm.trans hk')
    · exact a2 (hk.symm.trans hk')
    · exact a3 (hk.symm.trans hk')
    · exact a4 (hk.symm.trans hk')

/-- The absolute majorant of the fine kernel: `‖fineK x‖ ≤ (2+B) ρ (max ε ‖x‖)^{-3}` on the ball. -/
noncomputable def mkrCube (F : Pred) (N : ℕ) (Bs : ℕ → ℝ) (z : Pos) : ℝ :=
  (2 + max 0 (Bs 0)) * scRho N *
    (Metric.closedBall (0:Pos) (scRho N)).indicator (fun y => ((max (F.E.ε N) ‖y‖)^3)⁻¹) z

theorem mkr_cube_meas (F : Pred) (N : ℕ) (Bs : ℕ → ℝ) : Measurable (mkrCube F N Bs) := by
  unfold mkrCube
  apply Measurable.const_mul
  apply Measurable.indicator
  · exact ((measurable_const.max measurable_norm).pow_const 3).inv
  · exact measurableSet_closedBall

theorem mkr_cube_fine {F : Pred} {N : ℕ} {Bs : ℕ → ℝ} (hζ : Cutoff F.E.ζ)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (hε : 0 < F.E.ε N)
    (hρ : F.E.ε N ≤ scRho N) (z : Pos) :
    ‖fineK F.E F.Kt N z‖ ≤ mkrCube F N Bs z := by
  unfold mkrCube
  by_cases hz : ‖z‖ ≤ scRho N
  · have hm : max (F.E.ε N) ‖z‖ ≤ scRho N := max_le hρ hz
    have hm0 : 0 < max (F.E.ε N) ‖z‖ := lt_max_of_lt_left hε
    rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hz)]
    have hB : (0:ℝ) ≤ 2 + max 0 (Bs 0) := by positivity
    refine (cap_fine_bound hζ hsm hε hρ z).trans ?_
    have key : ((max (F.E.ε N) ‖z‖)^2)⁻¹ ≤ scRho N * ((max (F.E.ε N) ‖z‖)^3)⁻¹ := by
      calc ((max (F.E.ε N) ‖z‖)^2)⁻¹ = ((max (F.E.ε N) ‖z‖)^3)⁻¹ * max (F.E.ε N) ‖z‖ := by
            field_simp
        _ ≤ ((max (F.E.ε N) ‖z‖)^3)⁻¹ * scRho N :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = scRho N * ((max (F.E.ε N) ‖z‖)^3)⁻¹ := mul_comm _ _
    rw [div_eq_mul_inv]
    calc (2 + max 0 (Bs 0)) * ((max (F.E.ε N) ‖z‖)^2)⁻¹
        ≤ (2 + max 0 (Bs 0)) * (scRho N * ((max (F.E.ε N) ‖z‖)^3)⁻¹) :=
          mul_le_mul_of_nonneg_left key hB
      _ = (2 + max 0 (Bs 0)) * scRho N * ((max (F.E.ε N) ‖z‖)^3)⁻¹ := by ring
  · have hz' : scRho N ≤ ‖z‖ := (not_le.mp hz).le
    rw [cap_fine_support hζ hsm hε hρ hz',
      Set.indicator_of_notMem (fun h' => hz (mem_closedBall_zero_iff.mp h'))]
    simp

/-- The coefficient on the probe set, for a shifted array whose fine kernel is nonzero. -/
theorem mkr_coef_bound {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (i j : Fin N) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (hb : 0 < scBf N) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    (hc : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖) (t : ℝ) (ht : t ∈ Icc s F.θ)
    (hv : ‖(F.dz s (shift Zh ξ) i j t).1‖ ≤ scRho N) :
    t ∈ probeTimeSet (F:=F) s Zh i j ∧
      ‖F.coef s (shift Zh ξ) i j t‖ ≤ 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖ := by
  have hCf := h.env.data.C_pos
  have hset := probe_time_support s Zh P Bs T pad Cf cf 1 (scRho N) h hexp zero_le_one le_rfl
    (by simpa using hrho) ξ hξ i j
  refine ⟨hset ⟨ht, by simpa using hv⟩, ?_⟩
  by_cases hf : scBf N < ‖(F.rel s (shift Zh ξ) i j F.α).2‖
  · exact (frozen_coef_by_coarse F s Zh ξ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho
      hξ hc hf).1 t ht hv
  · have hw0 := hP.ω.2.2.1 _ (div_le_one_of_le₀ (not_lt.mp hf) hb.le)
    have hc0 : F.coef s (shift Zh ξ) i j t = 0 := by simp [Pred.coef, hw0]
    rw [hc0, norm_zero]
    have : 0 ≤ min 1 ‖(F.rel s Zh i j F.α).2‖ := le_min zero_le_one (norm_nonneg _)
    positivity

/-- The displacement of the clipped predictor between two classes: only the moved labels count. -/
theorem mkr_pair_position {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) (x : Pos × Pos) :
    ‖(F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1-
      (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N *
        ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), restorePairRow (F:=F) s Zh M e d := by
  let u := glue M ξ (Function.update ω e x)
  have hu : ∀ l, ‖u l‖ ≤ 1 := fun l => mkr_glue_unit M ξ _ l
  have hi : freeze M C₁ e u (M e).1 = freeze M C₂ e u (M e).1 :=
    (mkr_freeze_self hM C₁ e u _ (Or.inl rfl)).trans (mkr_freeze_self hM C₂ e u _ (Or.inl rfl)).symm
  have hj : freeze M C₁ e u (M e).2 = freeze M C₂ e u (M e).2 :=
    (mkr_freeze_self hM C₁ e u _ (Or.inr rfl)).trans (mkr_freeze_self hM C₂ e u _ (Or.inr rfl)).symm
  have hh := restore_predictor_relative s Zh (freeze M C₁ e u) (freeze M C₂ e u) P Bs T pad Cf cf h
    hexp (fun l => mkr_freeze_unit M C₁ e u hu l) (fun l => mkr_freeze_unit M C₂ e u hu l)
    (M e).1 (M e).2 (mkrMoved M C₁ C₂ e) hi hj
    (fun k hk => mkr_freeze_moved M C₁ C₂ hC e u k hk) hR hτ t ht
  refine hh.trans (le_of_eq ?_)
  rw [mkr_sum_moved M hM C₁ C₂ e (fun k => F.Bw s Zh (Icc F.α F.θ) (M e).1 k +
    F.Bw s Zh (Icc F.α F.θ) (M e).2 k)]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  unfold restorePairRow
  ring

/-- `restore_pair_gate` with the displacement of the moved labels only. -/
theorem mkr_pair_gate {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂)
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos × Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hb : 0 < scBf N)
    (hc : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (t : ℝ) (ht : t ∈ Icc s F.θ) (G : Pos → ℝ) (hG : ∀ z, 0 ≤ G z)
    (hd : ∀ z w, ‖z-w‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), restorePairRow (F:=F) s Zh M e d →
      ‖fineK F.E F.Kt N z-fineK F.E F.Kt N w‖ ≤ G z+G w)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    let i := (M e).1
    let j := (M e).2
    let Z := frozenArray Zh M ξ C₁ ω e x
    let Z' := frozenArray Zh M ξ C₂ ω e x
    let z := (F.dz s Z i j t).1
    let w := (F.dz s Z' i j t).1
    |inner ℝ (fineK F.E F.Kt N z-fineK F.E F.Kt N w) (F.coef s Z i j t)| ≤
      (probeTimeSet (F:=F) s Zh i j).indicator
        (fun _ => 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖*(G z+G w)) t := by
  classical
  dsimp only
  let i := (M e).1
  let j := (M e).2
  let Z := frozenArray Zh M ξ C₁ ω e x
  let Z' := frozenArray Zh M ξ C₂ ω e x
  let z := (F.dz s Z i j t).1
  let w := (F.dz s Z' i j t).1
  let H := probeTimeSet (F:=F) s Zh i j
  let B := 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖
  let D := fineK F.E F.Kt N
  have hCf := h.env.data.C_pos
  have hRight : 0 ≤ H.indicator (fun _ => B*(G z+G w)) t := by
    rw [indicator_apply]
    split_ifs
    · exact mul_nonneg (by unfold B; positivity) (add_nonneg (hG z) (hG w))
    · exact le_rfl
  change |inner ℝ (D z-D w) (F.coef s Z i j t)| ≤ H.indicator _ t
  by_cases h0 : inner ℝ (D z-D w) (F.coef s Z i j t) = 0
  · simpa [h0] using hRight
  have hfast : scBf N < ‖(F.rel s Z i j F.α).2‖ := by
    by_contra! hl
    have hw0 := hP.ω.2.2.1 _ (div_le_one_of_le₀ hl hb.le)
    exact h0 (by simp [Pred.coef,hw0])
  have heq := restore_receiver_fixed Zh M hM C₁ C₂ hC e (glue M ξ (Function.update ω e x))
  have hcoef : F.coef s Z i j = F.coef s Z' i j :=
    restore_coef_eq F s Z Z' i j heq.1 heq.2
  have hiEq : Z i = Z' i := heq.1
  have hjEq : Z j = Z' j := heq.2
  have hspeed : (F.rel s Z i j F.α) = (F.rel s Z' i j F.α) := by
    simp only [Pred.rel,Pred.path,hiEq,hjEq]
  have hfast' : scBf N < ‖(F.rel s Z' i j F.α).2‖ := by simpa only [hspeed] using hfast
  have hvisit : ‖z‖ ≤ scRho N ∨ ‖w‖ ≤ scRho N := by
    by_contra! hh
    have hz0 : D z = 0 := cap_fine_support h.env.cut h.ok.smoothed he heρ hh.1.le
    have hw0 : D w = 0 := cap_fine_support h.env.cut h.ok.smoothed he heρ hh.2.le
    exact h0 (by simp [hz0,hw0])
  have hgate : t ∈ H := by
    rcases hvisit with hv|hv
    · exact probe_time_support s Zh P Bs T pad Cf cf 1 (scRho N) h hexp zero_le_one le_rfl
        (by simpa using hrho) _ (frozen_array_unit M ξ C₁ ω e x) i j ⟨ht,by simpa only [z,Z,frozenArray,one_mul] using hv⟩
    · exact probe_time_support s Zh P Bs T pad Cf cf 1 (scRho N) h hexp zero_le_one le_rfl
        (by simpa using hrho) _ (frozen_array_unit M ξ C₂ ω e x) i j ⟨ht,by simpa only [w,Z',frozenArray,one_mul] using hv⟩
  have hcoefB : ‖F.coef s Z i j t‖ ≤ B := by
    rcases hvisit with hv|hv
    · exact (mkr_coef_bound s Zh _ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho hb
        (frozen_array_unit M ξ C₁ ω e x) hc t ht hv).2
    · rw [hcoef]
      exact (mkr_coef_bound s Zh _ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho hb
        (frozen_array_unit M ξ C₂ ω e x) hc t ht hv).2
  rw [indicator_of_mem hgate]
  have hzw := hd z w (mkr_pair_position s Zh ξ ω M hM C₁ C₂ hC e P Bs T pad Cf cf h hexp hR hτ t ht x)
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hzw hcoefB (norm_nonneg _) (add_nonneg (hG z) (hG w))).trans_eq (mul_comm _ _))

end ChaosF.S7

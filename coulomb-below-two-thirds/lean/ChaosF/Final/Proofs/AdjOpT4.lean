module

public import ChaosF.Final.Proofs.AdjOpG

/-! # ADJ-OP (T4): uniform `1/2`-Hölder bound of the fourth derivative of `G_h(u,·) = K * J_{h,u}`

Generic lemmas (`adj_opT_comp_holder`, `adj_opT_sum_holder`) and the Hölder clause of `kernelConv_holder_top`
applied to the components of `adj_op_i`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_opT_comp_holder {L : Pos →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {g : Pos → Pos} (hg : ContDiff ℝ 4 g)
    {H : ℝ} (hH : ∀ x y : Pos, ‖x - y‖ ≤ 1 → ‖iteratedFDeriv ℝ 4 g x - iteratedFDeriv ℝ 4 g y‖ ≤
      H * ‖x - y‖ ^ (1 / 2 : ℝ)) (x y : Pos) (hxy : ‖x - y‖ ≤ 1) :
    ‖iteratedFDeriv ℝ 4 (fun z => L (g z)) x - iteratedFDeriv ℝ 4 (fun z => L (g z)) y‖ ≤
      H * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  have key : ∀ z : Pos, iteratedFDeriv ℝ 4 (fun z => L (g z)) z =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 4 g z) := fun z =>
    L.iteratedFDeriv_comp_left (hg.contDiffAt (x := z)) (i := 4) le_rfl
  have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ 4 g x) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 4 g y) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 4 g x - iteratedFDeriv ℝ 4 g y) := by
    ext m
    simp
  rw [key x, key y, hsub]
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 4 g x - iteratedFDeriv ℝ 4 g y‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * (H * ‖x - y‖ ^ (1 / 2 : ℝ)) := mul_le_mul hL (hH x y hxy) (norm_nonneg _) zero_le_one
    _ = H * ‖x - y‖ ^ (1 / 2 : ℝ) := one_mul _

theorem adj_opT_sum_holder {ι : Type} (s : Finset ι) (F : ι → Pos → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ 4 (F i))
    (H : ι → ℝ) (hH : ∀ i ∈ s, ∀ x y : Pos, ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ 4 (F i) x - iteratedFDeriv ℝ 4 (F i) y‖ ≤ H i * ‖x - y‖ ^ (1 / 2 : ℝ))
    (x y : Pos) (hxy : ‖x - y‖ ≤ 1) :
    ‖iteratedFDeriv ℝ 4 (fun z => ∑ i ∈ s, F i z) x - iteratedFDeriv ℝ 4 (fun z => ∑ i ∈ s, F i z) y‖ ≤
      (∑ i ∈ s, H i) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  rw [iteratedFDeriv_sum hF, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hH i hi x y hxy)

theorem adj_opT_holder {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u ∈ adj_I T pad, ∀ (h : Phase → ℝ) (M : ℝ), ContDiff ℝ 4 h →
      (∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j h z‖ ≤ M) →
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ 4 (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) x -
          iteratedFDeriv ℝ 4 (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) y‖
          ≤ C₀ * M * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, c, hC0, hc, hb⟩ := adj_op_decay hD hpad
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral 4 hc
  obtain ⟨K₀, hK₀, hK⟩ := kernelConv_holder_top 4
  refine ⟨90 * K₀ * C * R₀, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₀) hC0.le) hR₀, ?_⟩
  intro u hu h M hh hhb
  have hM : 0 ≤ M := by
    have := hhb 0 (Nat.zero_le _) 0
    rw [norm_iteratedFDeriv_zero] at this
    exact (norm_nonneg _).trans this
  have hhb0 : ∀ z : Phase, |h z| ≤ M := fun z => by
    have := hhb 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  have hbh : ∀ z : Phase, ‖fderiv ℝ h z‖ ≤ M := fun z => by
    rw [adj_norm_fderiv]
    exact hhb 1 (by norm_num) z
  have hgs : ContDiff ℝ 1 (f u) := (adj_op_contDiff hD hpad hu).of_le (by simp)
  have hg5 : ContDiff ℝ 5 (f u) := (adj_op_contDiff hD hpad hu).of_le (by simp)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hg0 : ∀ z : Phase, ‖f u z‖ ≤ C * expW c z := fun z => by
    have := hb u hu z 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at this
  have hg1 : ∀ z : Phase, ‖fderiv ℝ (f u) z‖ ≤ C * expW c z := fun z => by
    rw [adj_norm_fderiv]
    exact hb u hu z 1 (by norm_num)
  have hgb : ∀ j : ℕ, j ≤ 5 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (f u) z‖ ≤ C * expW c z :=
    fun j hj z => hb u hu z j hj
  have hcomp : ∀ k : Fin 3, ∀ y : Pos, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y) =
      ∫ v : Pos, adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (y, v) := fun k y =>
    adj_op_inner_eq hc hC0.le hM hgs hh1 hg0 hg1 hhb0 hbh y (EuclideanSpace.single k (1 : ℝ)) (by simp)
  have hF : ∀ k : Fin 3, ContDiff ℝ 4 (adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ))) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ))) z‖
        ≤ 30 * M * C * expW c z := fun k =>
    adj_op_Fk_bound hg5 hgb hh hhb hC0.le hM _ (by simp)
  have hex : ∀ k : Fin 3, ContDiff ℝ 4 (fun x : Pos => ∫ v : Pos, adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) ∧
      (∀ j : ℕ, j ≤ 4 → ∀ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x‖ ≤ |30 * M * C| * R₀) ∧
      (∀ j : ℕ, j ≤ 4 → Integrable (fun x : Pos => iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x)) ∧
      (∀ j : ℕ, j ≤ 4 → ∫ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x‖ ≤ |30 * M * C| * R₀) := fun k =>
    hV (30 * M * C) _ (hF k).1 (hF k).2
  have hρeq : ∀ k : Fin 3, (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)) =
      fun x : Pos => ∫ v : Pos, adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v) :=
    fun k => funext (hcomp k)
  have hmeas : ∀ k : Fin 3, AEStronglyMeasurable (fun x : Pos => ∫ v : Pos,
      adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) volume := fun k =>
    (hex k).1.continuous.aestronglyMeasurable
  have hint : ∀ k : Fin 3, Integrable (fun x : Pos => ∫ v : Pos,
      adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) := fun k => by
    have h0 := (hex k).2.2.1 0 (Nat.zero_le _)
    refine (integrable_norm_iff (hmeas k)).1 ?_
    simpa only [norm_iteratedFDeriv_zero] using h0.norm
  have hRb : ∀ k : Fin 3, ∀ y : Pos,
      |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)| ≤ |30 * M * C| * R₀ := fun k y => by
    rw [hcomp k y, ← Real.norm_eq_abs]
    have := (hex k).2.1 0 (Nat.zero_le _) y
    rwa [norm_iteratedFDeriv_zero] at this
  have hρint : ∀ k : Fin 3, Integrable (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)) := fun k => by
    rw [hρeq k]
    exact hint k
  have hfun : (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) =
      fun x : Pos => ∑ k : Fin 3, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
          adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x) := by
    funext x
    show adj_kernelConvolution (adj_Jvec (f u) h) x = _
    rw [adj_op_kernel_parseval (adj_Jvec (f u) h) x hρint hRb]
    exact Finset.sum_congr rfl fun k _ => by rw [hρeq k]
  rw [hfun]
  have hR' : |30 * M * C| * R₀ = 30 * M * C * R₀ := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hC0.le)]
  have hKk : ∀ k : Fin 3, ContDiff ℝ 4 (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
      adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v))) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 → ‖iteratedFDeriv ℝ 4 (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v))) x -
        iteratedFDeriv ℝ 4 (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v))) y‖ ≤ K₀ * (|30 * M * C| * R₀) * ‖x - y‖ ^ (1 / 2 : ℝ) := fun k =>
    ⟨(hK _ _ (hex k).1 (fun j hj => (hex k).2.2.1 j hj) (hex k).2.1 (hex k).2.2.2).1,
     fun x y hxy => (hK _ _ (hex k).1 (fun j hj => (hex k).2.2.1 j hj) (hex k).2.1 (hex k).2.2.2).2.2 x y hxy⟩
  intro x y hxy
  have hn1 : ∀ k : Fin 3, ‖innerSL ℝ (EuclideanSpace.single k (1 : ℝ))‖ ≤ 1 := fun k => by
    rw [innerSL_apply_norm]
    simp
  have hsum := adj_opT_sum_holder (s := Finset.univ)
    (F := fun k : Fin 3 => fun x : Pos => (innerSL ℝ (EuclideanSpace.single k (1 : ℝ)))
      (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x))
    (fun k _ => (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp (hKk k).1)
    (H := fun _ => K₀ * (|30 * M * C| * R₀))
    (fun k _ x' y' hxy' => adj_opT_comp_holder (hn1 k) (hKk k).1 (fun a b hab => (hKk k).2 a b hab) x' y' hxy')
    x y hxy
  refine hsum.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hR']
  push_cast
  ring

end ChaosF.Proofs

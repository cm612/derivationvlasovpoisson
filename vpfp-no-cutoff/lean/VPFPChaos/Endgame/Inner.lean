module

public import VPFPChaos.Endgame.Setting
import VPFPChaos.Endgame.KernelIntegrals
import VPFPChaos.Endgame.IidQ
import VPFPChaos.Endgame.Close

/-! The stopped second moment of the inner force. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory Set VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Dynkin
open scoped NNReal ENNReal

private theorem mevKbD (I : Interaction) (b D : ℝ) : Measurable (KbD I b D) := by
  unfold KbD
  exact Measurable.ite ((measurableSet_le measurable_const (measurable_dper I.geom)).inter
    (measurableSet_lt (measurable_dper I.geom) measurable_const)) (kernel_measurable I) measurable_const

private theorem distinct2 {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    Function.Injective (![i,j] : Fin 2 → Fin N) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private theorem distinct3 {N : ℕ} {i j l : Fin N} (h : i ≠ j) (h' : i ≠ l) (h'' : j ≠ l) :
    Function.Injective (![i,j,l] : Fin 3 → Fin N) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

variable {I : Interaction} {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}
variable (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0)

noncomputable def innerKernelNorm (p : Sp S.N) (i j : Fin S.N) : ℝ :=
  ‖KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖

open Classical in
noncomputable def pairProd (p : Sp S.N) (i j l : Fin S.N) : ℝ≥0∞ :=
  if (t : ℝ≥0∞) < S.ζ p then ENNReal.ofReal (innerKernelNorm S t p i j * innerKernelNorm S t p i l) else 0

private theorem pairProd_meas (i j l : Fin S.N) : Measurable (fun p => pairProd S t p i j l) := by
  have hZ : Measurable (S.Z t) := (S.hstop.adapted t).mono (filt_le _) le_rfl
  have hx (k : Fin S.N) : Measurable (fun p : Sp S.N => (S.Z t p k).1) :=
    measurable_fst.comp ((measurable_pi_apply k).comp hZ)
  have hq (k : Fin S.N) : Measurable (fun p => innerKernelNorm S t p i k) :=
    ((mevKbD I _ _).comp (f := fun p => (S.Z t p i).1 - (S.Z t p k).1)
      ((hx i).sub (hx k))).norm
  exact Measurable.ite (measurableSet_lt measurable_const S.hstop.meas)
    (ENNReal.measurable_ofReal.comp ((hq j).mul (hq l))) measurable_const

theorem pairProd_dual (ht : t ≤ T) (i j l : Fin S.N) (hij : i ≠ j) (hil : i ≠ l) :
    let A := ENNReal.ofReal (c.C0 ^ 2) ^ (1 / 256 : ℝ)
    let B := ENNReal.ofReal (c.C0 ^ 3) ^ (1 / 256 : ℝ)
    (j = l → (∫⁻ p, pairProd S t p i j l ∂S.P) ≤ A *
      (∫⁻ z in Aset I.ε I.geom S.N c.A 2,
        ENNReal.ofReal (‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 1).1)‖ ^ 2) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I S.N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)) ∧
    (j ≠ l → (∫⁻ p, pairProd S t p i j l ∂S.P) ≤ B *
      (∫⁻ z in Aset I.ε I.geom S.N c.A 3,
        ENNReal.ofReal (‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 1).1)‖ *
          ‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 2).1)‖) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I S.N (by norm_num : 0 < 3) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)) := by
  dsimp only
  have hn {k : ℕ} (a b : Fin k) : Measurable
      (fun z : Fin k → Phase => ‖KbD I (bR S.N) (Dd S.N) ((z a).1 - (z b).1)‖) :=
    ((mevKbD I _ _).comp (f := fun z : Fin k → Phase => (z a).1 - (z b).1)
      ((measurable_fst.comp (measurable_pi_apply a)).sub
        (measurable_fst.comp (measurable_pi_apply b)))).norm
  constructor
  · rintro rfl
    let h (z : Fin 2 → Phase) := ENNReal.ofReal (‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 1).1)‖ ^ 2)
    have hm : Measurable h := ENNReal.measurable_ofReal.comp ((hn 0 1).pow_const 2)
    have hs (a b z) : h (shift a b z) = h z := by simp [h, shift, add_sub_add_right_eq_sub]
    refine le_trans ?_ (S.hstop.dual 2 (by norm_num) ![i,j] (distinct2 hij) t ht h hm hs)
    apply lintegral_mono
    intro p
    by_cases hz : (t : ℝ≥0∞) < S.ζ p
    · simp [pairProd, innerKernelNorm, h, hz, CompSetting.Z, min_eq_left hz.le, pow_two]
    · simp [pairProd, hz]
  · intro hjl
    let h (z : Fin 3 → Phase) := ENNReal.ofReal
      (‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 1).1)‖ *
        ‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 2).1)‖)
    have hm : Measurable h := ENNReal.measurable_ofReal.comp ((hn 0 1).mul (hn 0 2))
    have hs (a b z) : h (shift a b z) = h z := by simp [h, shift, add_sub_add_right_eq_sub]
    refine le_trans ?_ (S.hstop.dual 3 (by norm_num) ![i,j,l] (distinct3 hij hil hjl) t ht h hm hs)
    apply lintegral_mono
    intro p
    by_cases hz : (t : ℝ≥0∞) < S.ζ p
    · simp [pairProd, innerKernelNorm, h, hz, CompSetting.Z, min_eq_left hz.le]
    · simp [pairProd, hz]

open Classical in
private theorem inner_lintegral_expanded :
    ∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact t p, ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖ ^ 2) ∂S.P
      ≤ (((S.N : ℝ≥0∞)^2)⁻¹) * ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i,
        ∑ l ∈ Finset.univ.erase i, ∫⁻ p, pairProd S t p i j l ∂S.P := by
  let n : ℝ≥0∞ := S.N
  have hscale : ENNReal.ofReal (((S.N : ℝ)⁻¹) ^ 2) = (n ^ 2)⁻¹ := by
    have hN : 0 < (S.N : ℝ) := by exact_mod_cast (show 0 < S.N by have := S.hN; omega)
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hN.le), ENNReal.ofReal_inv_of_pos hN,
      ENNReal.ofReal_natCast, ENNReal.inv_pow]
  let G (i j : Fin S.N) (p : Sp S.N) := ∑ l ∈ Finset.univ.erase i, pairProd S t p i j l
  have hg (i j : Fin S.N) : Measurable (G i j) :=
    Finset.measurable_sum _ fun l _ => pairProd_meas S t i j l
  calc
    _ ≤ ∫⁻ p, (n ^ 2)⁻¹ * ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, G i j p ∂S.P := by
      apply lintegral_mono
      intro p
      by_cases hp : (t : ℝ≥0∞) < S.ζ p
      swap
      · simp [CompSetting.Iact, hp]
      have hterm (i : Fin S.N) :
          ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖ ^ 2 ≤
          ((S.N : ℝ)⁻¹) ^ 2 * (∑ j ∈ Finset.univ.erase i, innerKernelNorm S t p i j) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        gcongr
        exact norm_sum_le _ _
      have hsum (i : Fin S.N) : (∑ j ∈ Finset.univ.erase i, innerKernelNorm S t p i j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, innerKernelNorm S t p i j * innerKernelNorm S t p i l := by
        rw [pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
      refine (ENNReal.ofReal_le_ofReal
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans (Finset.sum_le_sum fun i _ => hterm i))).trans_eq ?_
      rw [← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg _), hscale]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsum i]
      have hnn (j l : Fin S.N) : 0 ≤ innerKernelNorm S t p i j * innerKernelNorm S t p i l :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun l _ => hnn j l)]
      apply Finset.sum_congr rfl
      intro j _
      rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hnn j l)]
      simp [G, pairProd, hp]
    _ = (n ^ 2)⁻¹ * ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i,
        ∑ l ∈ Finset.univ.erase i, ∫⁻ p, pairProd S t p i j l ∂S.P := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => hg i j)]
      congr 1
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hg i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_finsetSum _ (fun j _ => hg i j)]
      apply Finset.sum_congr rfl
      intro j _
      exact lintegral_finsetSum _ fun l _ => pairProd_meas S t i j l
open Classical in
private theorem sum_triples_le (F : Fin S.N → Fin S.N → Fin S.N → ℝ≥0∞) (A B : ℝ≥0∞)
    (hd : ∀ i j, i ≠ j → F i j j ≤ A)
    (ho : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → F i j l ≤ B) :
    (((S.N : ℝ≥0∞)^2)⁻¹) * ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i,
        ∑ l ∈ Finset.univ.erase i, F i j l ≤ A + (S.N : ℝ≥0∞) * B := by
  let n : ℝ≥0∞ := S.N
  have hn0 : n ≠ 0 := by have := S.hN; simp [n]; omega
  have hnT : n ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    _ ≤ (n ^ 2)⁻¹ * ∑ i : Fin S.N, ∑ _j : Fin S.N, (A + n * B) := by
      gcongr with i hi
      refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      rw [← Finset.sum_erase_add _ _ hj]
      have h := Finset.sum_le_sum (s := (Finset.univ.erase i).erase j) (g := fun _ => B)
        (fun l hl => ho i j l hji.symm ((Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm)
          ((Finset.mem_erase.mp hl).1.symm))
      rw [add_comm A, ← show (∑ _l : Fin S.N, B) = n * B by simp [n, nsmul_eq_mul]]
      exact add_le_add (h.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))) (hd i j hji.symm)
    _ = A + n * B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (n^2)⁻¹ * (n * (n * (A + n*B))) = _
      rw [← mul_assoc n n, ← pow_two, ← mul_assoc, ENNReal.inv_mul_cancel
        (pow_ne_zero _ hn0) (ENNReal.pow_ne_top hnT), one_mul]

open Classical in
private theorem inner_lintegral_le (A B : ℝ≥0∞)
    (hd : ∀ i j : Fin S.N, i ≠ j → ∫⁻ p, pairProd S t p i j j ∂S.P ≤ A)
    (ho : ∀ i j l : Fin S.N, i ≠ j → i ≠ l → j ≠ l →
      ∫⁻ p, pairProd S t p i j l ∂S.P ≤ B) :
    ∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact t p, ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖ ^ 2) ∂S.P
      ≤ A + (S.N : ℝ≥0∞) * B := by
  exact (inner_lintegral_expanded S t).trans (sum_triples_le S _ A B hd ho)

/-- The contribution of the inner cutoff field to the active-label second moment. -/
theorem inner_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    ∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact t p, ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖ ^ 2) ∂S.P
      ≤ ENNReal.ofReal (C * (bR S.N ^ (d0 - 4) + (S.N : ℝ) ^ (1 + 1 / 256 : ℝ) *
          Dd S.N ^ (2 * (d0 - 2)))) := by
  by_cases hc : 0 < c.l0 ∧ 2 * I.c * c.l0 ≤ 1
  swap
  · exact ⟨0,0,fun S => (hc ⟨S.hc.1,S.hc.2.1⟩).elim⟩
  obtain ⟨C,N0,hC⟩ := inner_integrals I c.A c.l0 hc.1 hc.2
  let A : ℝ := (c.C0 ^ 2) ^ (1 / 256 : ℝ) * max C 0
  let B : ℝ := (c.C0 ^ 3) ^ (1 / 256 : ℝ) * max C 0
  refine ⟨max A B,N0,fun S hN t ht => ?_⟩
  have hC0 : 0 ≤ c.C0 := by linarith [S.hc.2.2.2.2.2.2]
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (pow_nonneg hC0 _) _) (le_max_right _ _)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (pow_nonneg hC0 _) _) (le_max_right _ _)
  have hn : 0 < (S.N : ℝ) := by exact_mod_cast (show 0 < S.N by have := S.hN; omega)
  let b := bR S.N ^ (d0 - 4)
  let D := Dd S.N ^ (2 * (d0 - 2))
  let n := (S.N : ℝ)
  have hb : 0 ≤ b := Real.rpow_nonneg (Real.rpow_nonneg hn.le _) _
  have hD : 0 ≤ D := Real.rpow_nonneg (Real.rpow_nonneg hn.le _) _
  have hnD : 0 ≤ n ^ (1 / 256 : ℝ) * D := mul_nonneg (Real.rpow_nonneg hn.le _) hD
  obtain ⟨h₂,h₃⟩ := hC S.N hN c.κ T t S.hc.2.2.1 (by simpa [mul_comm] using S.hc.2.2.2.1) ht
  refine (inner_lintegral_le S t (ENNReal.ofReal (A*b)) (ENNReal.ofReal (B*(n ^ (1/256 : ℝ)*D)))
    (fun i j hij => ?_) (fun i j l hij hil hjl => ?_)).trans ?_
  · refine ((pairProd_dual S t ht i j j hij hij).1 rfl).trans ?_
    have h₂' := h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hb))
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hC0 _) (by norm_num)]
    calc
      _ ≤ ENNReal.ofReal ((c.C0 ^ 2) ^ (1/256 : ℝ)) * ENNReal.ofReal (max C 0 * b) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hC0 _) _)]
        congr 1
        dsimp [A,b]
        ring
  · refine ((pairProd_dual S t ht i j l hij hil).2 hjl).trans ?_
    have h₃' := h₃.trans (ENNReal.ofReal_le_ofReal (show C * n ^ (1/256 : ℝ) * D ≤
        max C 0 * (n ^ (1/256 : ℝ) * D) by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnD))
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hC0 _) (by norm_num)]
    calc
      _ ≤ ENNReal.ofReal ((c.C0 ^ 3) ^ (1/256 : ℝ)) *
          ENNReal.ofReal (max C 0 * (n ^ (1/256 : ℝ) * D)) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hC0 _) _)]
        congr 1
        dsimp [B,n,D]
        ring
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le,
      ← ENNReal.ofReal_add (mul_nonneg hA hb) (mul_nonneg hn.le (mul_nonneg hB hnD))]
    apply ENNReal.ofReal_le_ofReal
    change A*b + n*(B*(n ^ (1/256 : ℝ)*D)) ≤ max A B * (b + n ^ (1+1/256 : ℝ)*D)
    rw [Real.rpow_add hn, Real.rpow_one, mul_add]
    calc
      _ = A*b + B*(n * n ^ (1/256 : ℝ)*D) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


/-- Joint measurability of the stopped cutoff-force products, also in time. -/
theorem pairProd_joint (i j l : Fin S.N) :
    Measurable (fun r : ℝ × Sp S.N => pairProd S r.1.toNNReal r.2 i j l) := by
  have hz : Measurable (Function.uncurry S.Z) :=
    measurable_uncurry_of_continuous_of_measurable (Z_continuous S)
      (fun t => (S.hstop.adapted t).mono (filt_le _) le_rfl)
  have hZ : Measurable (fun r : ℝ × Sp S.N => S.Z r.1.toNNReal r.2) :=
    hz.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hx (k : Fin S.N) :
      Measurable (fun r : ℝ × Sp S.N => (S.Z r.1.toNNReal r.2 k).1) :=
    measurable_fst.comp ((measurable_pi_apply k).comp hZ)
  have hf (k : Fin S.N) :
      Measurable (fun r : ℝ × Sp S.N => innerKernelNorm S r.1.toNNReal r.2 i k) := by
    have hh : Measurable (fun r : ℝ × Sp S.N =>
      (S.Z r.1.toNNReal r.2 i).1 - (S.Z r.1.toNNReal r.2 k).1) := (hx i).sub (hx k)
    exact ((mevKbD I _ _).comp hh).norm
  exact Measurable.ite
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp measurable_fst)) (S.hstop.meas.comp measurable_snd))
    (ENNReal.measurable_ofReal.comp ((hf j).mul (hf l))) measurable_const

open Classical in
/-- Count the diagonal and off-diagonal terms after integrating each in time. -/
theorem inner_lintegral_time_le [SFinite S.P] (A B : ℝ≥0∞)
    (hd : ∀ i j : Fin S.N, i ≠ j →
      ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, pairProd S u.toNNReal p i j j ∂S.P) ≤ A)
    (ho : ∀ i j l : Fin S.N, i ≠ j → i ≠ l → j ≠ l →
      ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, pairProd S u.toNNReal p i j l ∂S.P) ≤ B) :
    ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact u.toNNReal p,
      ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, KbD I (bR S.N) (Dd S.N)
        ((S.Z u.toNNReal p i).1 - (S.Z u.toNNReal p j).1)‖^2) ∂S.P) ≤
      A + (S.N : ℝ≥0∞) * B := by
  let F (i j l : Fin S.N) (u : ℝ) := ∫⁻ p, pairProd S u.toNNReal p i j l ∂S.P
  let G (i j : Fin S.N) (u : ℝ) := ∑ l ∈ Finset.univ.erase i, F i j l u
  have hf (i j l : Fin S.N) : Measurable (F i j l) := (pairProd_joint S i j l).lintegral_prod_right'
  have hg (i j : Fin S.N) : Measurable (G i j) :=
    Finset.measurable_sum _ fun l _ => hf i j l
  let n : ℝ≥0∞ := S.N
  calc
    _ ≤ ∫⁻ u in Icc (0 : ℝ) T, (n^2)⁻¹ * ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, G i j u :=
      lintegral_mono fun u => inner_lintegral_expanded S u.toNNReal
    _ = (n^2)⁻¹ * ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i,
        ∑ l ∈ Finset.univ.erase i, ∫⁻ u in Icc (0 : ℝ) T, F i j l u := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => hg i j)]
      congr 1
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hg i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_finsetSum _ (fun j _ => hg i j)]
      apply Finset.sum_congr rfl
      intro j _
      exact lintegral_finsetSum _ fun l _ => hf i j l
    _ ≤ _ := sum_triples_le S _ A B hd ho
end VPFPChaos.Endgame

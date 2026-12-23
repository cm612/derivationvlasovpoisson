module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import VPFPChaos.Endgame.DefsForce
public import VPFPChaos.Hierarchy.FluxGeom
public import VPFPChaos.Setting.Oddness

/-! Row and column bounds for the cost of deleting labels. -/

@[expose] public section

namespace VPFPChaos
open CoulombCutoff
open scoped BigOperators
open VPFPChaos.Hierarchy (rd)

/-- The squared sums of the retained columns are bounded by the number
of such columns times the square of the common row and column bound. -/
theorem deleted_columns {N : ℕ} (a : Fin N → Fin N → ℝ) (ha : ∀ i j, 0 ≤ a i j) {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ i, ∑ j, a i j ≤ A) (hcol : ∀ j, ∑ i, a i j ≤ A) (J : Finset (Fin N)) :
    ∑ i, (∑ j ∈ J, a i j) ^ 2 ≤ A ^ 2 * J.card := by
  classical
  have hJ (i : Fin N) : ∑ j ∈ J, a i j ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun j _ _ => ha i j)).trans (hrow i)
  calc
    _ ≤ ∑ i, A * ∑ j ∈ J, a i j := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hJ i) (Finset.sum_nonneg fun j _ => ha i j)
    _ = A * ∑ i, ∑ j ∈ J, a i j := by rw [Finset.mul_sum]
    _ = A * ∑ j ∈ J, ∑ i, a i j := by rw [Finset.sum_comm]
    _ ≤ A * ∑ _j ∈ J, A := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hcol j) hA
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, pow_two]; ring

/-- Cauchy--Schwarz for the five contributions to a force difference. -/
private theorem w2_five_norm_sq (a b c d e : Pos) :
    ‖a+b+c+d+e‖^2 ≤ 5*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖e‖^2) := by
  have h : ‖a+b+c+d+e‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖ := by
    calc
      _ ≤ ‖a+b+c+d‖+‖e‖ := norm_add_le _ _
      _ ≤ (‖a+b+c‖+‖d‖)+‖e‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ((‖a+b‖+‖c‖)+‖d‖)+‖e‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖a‖-‖e‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),
    sq_nonneg (‖b‖-‖e‖),sq_nonneg (‖c‖-‖d‖),sq_nonneg (‖c‖-‖e‖),
    sq_nonneg (‖d‖-‖e‖)]

/-- On the retained configurations, decompose the force into its inner,
centered, deleted-column, missing-mass and bias parts. The positive
cutoff and nonnegative lower radius exclude the lattice issue; the
column bound is an explicit input, as approved in the W2 orders. -/
theorem force_decomposition (I : Interaction) :
    ∃ C : ℝ, ∀ (N : ℕ) (z : Config N) (J : Finset (Fin N)) (x : Fin N → Pos)
    (E h : Pos → Pos) (b D A1 Bb Bh : ℝ) (m : ℕ), 0 < D → 0 ≤ b →
    0 ≤ A1 → J.card + m = N → (∀ i ∈ J, x i = (z i).1) →
    (∀ i ∈ J, ∀ j, j ≠ i → b < rd I.geom (z i).1 (z j).1) →
    (∀ i, (N : ℝ)⁻¹ * ∑ j, ‖KD I D ((z i).1 - (z j).1)‖ ≤ A1) →
    (∀ j, (N : ℝ)⁻¹ * ∑ i, ‖KD I D ((z i).1 - (z j).1)‖ ≤ A1) →
    (∀ y, ‖h y - E y‖ ≤ Bb) → (∀ y, ‖h y‖ ≤ Bh) →
      ∑ i ∈ J, ‖force I N z i - E (x i)‖ ^ 2 ≤ C * (∑ i ∈ J, ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, KbD I b D ((z i).1 - (z j).1)‖ ^ 2
        + ∑ i, ‖Yvec I N D h x J i‖ ^ 2 + A1 ^ 2 * m + ((m : ℝ) + 1) ^ 2 * Bh ^ 2 / N + N * Bb ^ 2) := by
  classical
  refine ⟨5, ?_⟩
  intro N z J x E h b D A1 Bb Bh m hD hb hA1 hm hx hsep hrow hcol hBb hBh
  let g := fun i j => KD I D ((z i).1 - (z j).1)
  let w := fun i j => KbD I b D ((z i).1 - (z j).1)
  let q := (N : ℝ)⁻¹
  let t := ((m : ℝ) + 1)/N
  let W := fun i => q • ∑ j ∈ Finset.univ.erase i, w i j
  let Y := Yvec I N D h x J
  let G := fun i => q • ∑ j ∈ Jᶜ, g i j
  let B := fun i => h (x i) - E (x i)
  let M := fun i => -(t • h (x i))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcount : (J.card : ℝ) + m = N := by exact_mod_cast hm
  have hjle : (J.card : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdecomp (i : Fin N) (hi : i ∈ J) :
      force I N z i - E (x i) = W i + Y i + G i + M i + B i := by
    have hn : (0 : ℝ) < N := by
      exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    have hsplit (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
        I.K ((z i).1-(z j).1) = w i j + g i j := by
      have hr : b ≤ dper I.geom ((z i).1-(z j).1) := (hsep i hi j (Finset.ne_of_mem_erase hj)).le
      by_cases hh : D ≤ dper I.geom ((z i).1-(z j).1)
      · simp [w,g,KbD,KD,hh,not_lt_of_ge hh]
      · simp [w,g,KbD,KD,hh,hr,lt_of_not_ge hh]
    have hsub : J.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ J)
    have hdiff : (Finset.univ.erase i) \ (J.erase i) = Jᶜ := by
      ext j
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]
    have hgs : (∑ j ∈ Finset.univ.erase i, g i j) =
        (∑ j ∈ J.erase i, g i j)+(∑ j ∈ Jᶜ, g i j) := by
      rw [add_comm, ← hdiff]
      exact (Finset.sum_sdiff hsub).symm
    have hy : Y i = q • (∑ j ∈ J.erase i, g i j) -
        (q * ((J.erase i).card : ℝ)) • h (x i) := by
      unfold Y Yvec
      rw [ite_eq_left hi]
      have hsum : (∑ j ∈ J.erase i, (KD I D (x i - x j) - h (x i))) =
          ∑ j ∈ J.erase i, (g i j - h (x i)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hx i hi, hx j (Finset.mem_of_mem_erase hj)]
      rw [hsum, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hc : (J.erase i).card + 1 = J.card := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    have hcr : ((J.erase i).card : ℝ) + 1 = J.card := by exact_mod_cast hc
    have htq : q * ((J.erase i).card : ℝ) + t = 1 := by
      dsimp [q,t]
      field_simp
      linarith
    have hm' : (q * ((J.erase i).card : ℝ)) • h (x i) + t • h (x i) = h (x i) := by
      rw [← add_smul, htq, one_smul]
    unfold force
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, smul_add, hgs, smul_add]
    rw [hy]
    change W i + (q • (∑ j ∈ J.erase i, g i j) + G i) - E (x i) = _
    have hcanc : -(q * ((J.erase i).card : ℝ)) • h (x i) + M i + B i = - E (x i) := by
      change -(q * ((J.erase i).card : ℝ)) • h (x i) + -(t • h (x i)) +
        (h (x i) - E (x i)) = _
      rw [neg_smul, ← neg_add]
      rw [hm']
      abel
    calc
      _ = W i + (q • ∑ j ∈ J.erase i, g i j) + G i +
          (-(q * ((J.erase i).card : ℝ)) • h (x i) + M i + B i) := by rw [hcanc]; abel
      _ = _ := by rw [neg_smul]; abel
  let a := fun i j => q * ‖g i j‖
  have ha i j : 0 ≤ a i j := mul_nonneg hq (norm_nonneg _)
  have haR i : ∑ j, a i j ≤ A1 := by simpa [a,← Finset.mul_sum,g,q] using hrow i
  have haC j : ∑ i, a i j ≤ A1 := by simpa [a,← Finset.mul_sum,g,q] using hcol j
  have haK : (Jᶜ.card : ℝ) = m := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact_mod_cast (by omega : N - J.card = m)
  have hG (i : Fin N) : ‖G i‖ ≤ ∑ j ∈ Jᶜ, a i j := by
    change ‖q • ∑ j ∈ Jᶜ, g i j‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    have hn := norm_sum_le (s := Jᶜ) (f := g i)
    simpa only [a, Finset.mul_sum] using mul_le_mul_of_nonneg_left hn hq
  have hGsum : ∑ i ∈ J, ‖G i‖^2 ≤ A1^2 * m := by
    calc
      _ ≤ ∑ i, ‖G i‖^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ i, (∑ j ∈ Jᶜ, a i j)^2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hG i) 2)
      _ ≤ _ := by simpa only [haK] using deleted_columns a ha hA1 haR haC Jᶜ
  have hYsum : ∑ i ∈ J, ‖Y i‖^2 ≤ ∑ i, ‖Y i‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hBp : 0 ≤ Bb := (norm_nonneg _).trans (hBb 0)
  have hMp : 0 ≤ Bh := (norm_nonneg _).trans (hBh 0)
  have hBsum : ∑ i ∈ J, ‖B i‖^2 ≤ (N : ℝ)*Bb^2 := by
    calc
      _ ≤ ∑ _i ∈ J, Bb^2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hBb (x i)) 2)
      _ = (J.card : ℝ)*Bb^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hjle (sq_nonneg _)
  have hMsum : ∑ i ∈ J, ‖M i‖^2 ≤ ((m : ℝ)+1)^2*Bh^2/N := by
    calc
      _ ≤ ∑ _i ∈ J, (t*Bh)^2 := Finset.sum_le_sum (fun i _ => by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        change ‖-(t • h (x i))‖ ≤ _
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hBh (x i)) ht)
      _ = (J.card : ℝ)*(t*Bh)^2 := by simp
      _ ≤ (N : ℝ)*(t*Bh)^2 := mul_le_mul_of_nonneg_right hjle (sq_nonneg _)
      _ = _ := by
        by_cases hN : N = 0
        · simp [hN,t]
        · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
          dsimp [t]
          field_simp
  calc
    _ ≤ ∑ i ∈ J, 5*(‖W i‖^2+‖Y i‖^2+‖G i‖^2+‖M i‖^2+‖B i‖^2) :=
      Finset.sum_le_sum (fun i hi => by rw [hdecomp i hi]; exact w2_five_norm_sq _ _ _ _ _)
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      change 5 * _ ≤ 5 * ((∑ i ∈ J, ‖W i‖^2) + _ + _ + _ + _)
      linarith only [hYsum,hGsum,hMsum,hBsum]


/-- Kernel parity converts the row assumption into the missing column
assumption, with the same constant. -/
theorem force_decomposition' (I : Interaction) :
    ∃ C : ℝ, ∀ (N : ℕ) (z : Config N) (J : Finset (Fin N)) (x : Fin N → Pos)
    (E h : Pos → Pos) (b D A1 Bb Bh : ℝ) (m : ℕ), 0 < D → 0 ≤ b →
    0 ≤ A1 → J.card + m = N → (∀ i ∈ J, x i = (z i).1) →
    (∀ i ∈ J, ∀ j, j ≠ i → b < rd I.geom (z i).1 (z j).1) →
    (∀ i, (N : ℝ)⁻¹ * ∑ j, ‖KD I D ((z i).1 - (z j).1)‖ ≤ A1) →
    (∀ y, ‖h y - E y‖ ≤ Bb) → (∀ y, ‖h y‖ ≤ Bh) →
      ∑ i ∈ J, ‖force I N z i - E (x i)‖ ^ 2 ≤ C * (∑ i ∈ J, ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, KbD I b D ((z i).1 - (z j).1)‖ ^ 2
        + ∑ i, ‖Yvec I N D h x J i‖ ^ 2 + A1 ^ 2 * m + ((m : ℝ) + 1) ^ 2 * Bh ^ 2 / N + N * Bb ^ 2) := by
  obtain ⟨C,hC⟩ := force_decomposition I
  refine ⟨C,?_⟩
  intro N z J x E h b D A1 Bb Bh m hD hb hA1 hm hx hsep hrow hBb hBh
  refine hC N z J x E h b D A1 Bb Bh m hD hb hA1 hm hx hsep hrow ?_ hBb hBh
  intro j
  refine (le_of_eq (congrArg ((N : ℝ)⁻¹ * ·) ?_)).trans (hrow j)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : dper I.geom ((z i).1-(z j).1) = dper I.geom ((z j).1-(z i).1) :=
    VPFPChaos.Hierarchy.rd_comm I.geom (z i).1 (z j).1
  by_cases hg : D ≤ dper I.geom ((z i).1-(z j).1)
  · have hn : (z i).1-(z j).1 ∉ I.geom.periods := by
      intro hx'
      have hz : dper I.geom ((z i).1-(z j).1) = 0 := Metric.infDist_zero_of_mem hx'
      rw [hz] at hg
      exact hD.not_ge hg
    have hgr : D ≤ dper I.geom ((z j).1-(z i).1) := he ▸ hg
    simp only [KD,ite_eq_left hg,ite_eq_left hgr]
    rw [show (z j).1-(z i).1 = -((z i).1-(z j).1) from (neg_sub _ _).symm,
      K_neg I hn,norm_neg]
  · have hgr : ¬ D ≤ dper I.geom ((z j).1-(z i).1) := he ▸ hg
    simp only [KD,ite_eq_right hg,ite_eq_right hgr]

end VPFPChaos

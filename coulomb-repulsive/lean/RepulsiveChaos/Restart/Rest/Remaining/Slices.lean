module
public import RepulsiveChaos.Restart.Rest.Remaining.Kernel

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Counting lemma: symmetric nonnegative weights on pairs with `i ∈ O ∨ j ∈ O` are at most twice
the row sums over `i ∈ O`. -/
theorem far_pair_comb {N : ℕ} (O : Finset (Fin N)) (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hPiff : ∀ i j, P i j ↔ P j i) (h : Fin N → Fin N → ℝ) (hsymm : ∀ i j, h i j = h j i)
    (hnn : ∀ i j, 0 ≤ h i j) :
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (if (i ∈ O ∨ j ∈ O) ∧ P i j then h i j else 0) ≤
      2 * ∑ i ∈ O, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if P i j then h i j else 0) := by
  have hstep1 : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if (i ∈ O ∨ j ∈ O) ∧ P i j then h i j else 0) ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if (i ∈ O ∨ j ∈ O) ∧ P i j then h i j else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.ne'
    · intro j _ _
      split_ifs
      · exact hnn i j
      · exact le_rfl
  have hstep2 : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (if (i ∈ O ∨ j ∈ O) ∧ P i j then h i j else 0) ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((if i ∈ O ∧ P i j then h i j else 0) + (if j ∈ O ∧ P i j then h i j else 0)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hi : i ∈ O <;> by_cases hj : j ∈ O <;> by_cases hp : P i j <;>
      simp [hi, hj, hp, hnn i j]
  have hstep3 : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (if i ∈ O ∧ P i j then h i j else 0) =
      ∑ i ∈ O, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if P i j then h i j else 0) := by
    have e : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if i ∈ O ∧ P i j then h i j else 0)) =
        if i ∈ O then ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if P i j then h i j else 0)
        else 0 := by
      intro i
      split_ifs with hi
      · simp only [hi, true_and]
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_ite_mem, Finset.univ_inter]
  have hstep4 : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (if j ∈ O ∧ P i j then h i j else 0) =
      ∑ i ∈ O, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if P i j then h i j else 0) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    have e : ∀ j, (∑ i, if j ≠ i then (if j ∈ O ∧ P i j then h i j else 0) else 0) =
        if j ∈ O then ∑ i, (if j ≠ i then (if P j i then h j i else 0) else 0) else 0 := by
      intro j
      split_ifs with hj
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hne : j ≠ i
        · by_cases hp : P i j
          · have hq : P j i := (hPiff i j).mp hp
            rw [if_pos hne, if_pos hne, if_pos ⟨hj, hp⟩, if_pos hq, hsymm i j]
          · have hq : ¬ P j i := fun h' => hp ((hPiff i j).mpr h')
            rw [if_pos hne, if_pos hne, if_neg (fun h' => hp h'.2), if_neg hq]
        · rw [if_neg hne, if_neg hne]
      · simp [hj]
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  have := hstep1.trans hstep2
  simp only [Finset.sum_add_distrib] at this
  rw [hstep3, hstep4] at this
  linarith

/-- Per-pair bound: for `x = z.1 - z'.1 ≠ 0`, the centred score is at most `2 Cs` times the near-kernel
bound plus the centring terms `3 Cc R`. -/
theorem far_pair_bound {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (u : ℝ) (Cs Cc : ℝ)
    (hCs : ∀ z z', ‖score f u z - score f u z'‖ ≤ 2*Cs)
    (hker : (∀ x : Pos, x ≠ 0 → ‖nearForce χ δ σ N x‖ ≤ (‖x‖^2)⁻¹) ∧
      (∀ x : Pos, 2*radiusR δ N < ‖x‖ → nearForce χ δ σ N x = 0))
    (hcent : (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) u z a ∂markLaw f u| ≤ Cc*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) u a b ∂markLaw f u ∂markLaw f u| ≤ Cc*radiusR δ N)
    (hCs0 : 0 ≤ Cs) (z z' : Phase) (hx : z.1 - z'.1 ≠ 0) :
    |centredScore f (nearForce χ δ σ N) u z z'| ≤
      2*Cs*(if ‖z.1 - z'.1‖ ≤ 2*radiusR δ N then (‖z.1 - z'.1‖^2)⁻¹ else 0) + 3*Cc*radiusR δ N := by
  have hU : ∀ a b : Phase, pairScore f (nearForce χ δ σ N) u a b = pairScore f (nearForce χ δ σ N) u b a :=
    fun a b => pairScore_symm f _ (fun x => nearForce_odd χ δ σ N x) u a b
  have hsplit := centre_kernel_split (markLaw f u) (pairScore f (nearForce χ δ σ N) u) hU z z'
  have hA : |pairScore f (nearForce χ δ σ N) u z z'| ≤
      2*Cs*(if ‖z.1 - z'.1‖ ≤ 2*radiusR δ N then (‖z.1 - z'.1‖^2)⁻¹ else 0) := by
    unfold pairScore
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hKb : ‖nearForce χ δ σ N (z.1 - z'.1)‖ ≤
        (if ‖z.1 - z'.1‖ ≤ 2*radiusR δ N then (‖z.1 - z'.1‖^2)⁻¹ else 0) := by
      by_cases h : ‖z.1 - z'.1‖ ≤ 2*radiusR δ N
      · rw [if_pos h]; exact hker.1 _ hx
      · rw [if_neg h, hker.2 _ (not_le.mp h), norm_zero]
    exact mul_le_mul (hCs z z') hKb (norm_nonneg _) (by linarith)
  have hcS := hcent.1 z
  have hcS' := hcent.1 z'
  have hcSS := hcent.2
  show |centreKernel (markLaw f u) (pairScore f (nearForce χ δ σ N) u) z z'| ≤ _
  linarith [hsplit, hA, hcS, hcS', hcSS]

/-- (IP3-5) Far pairs at ONE time, ABSOLUTE form: the sum of `|centredScore|` over the far pairs
(`d ≤ ‖x_ij‖`) with `i ∈ O ∨ j ∈ O` is at most `|O| (4 Cs Rrow + 8 Cc R)` after multiplication by `charge N`.
Route: `far_pair_comb` (symmetric weights, factor 2), `far_pair_bound` per pair, and the row hypothesis
`hrow` for the near-kernel part; the centring part is `|O| (N-1) 3 |Cc| R charge ≤ 3 |Cc| R |O|`. -/
theorem far_slice_bound {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (u : ℝ) (W : Config N) (O : Finset (Fin N)) (d Cs Cc Rrow : ℝ)
    (hN : 1 ≤ N)
    (hCs : ∀ z z', ‖score f u z - score f u z'‖ ≤ 2*Cs) (hCs0 : 0 ≤ Cs)
    (hcent : (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) u z a ∂markLaw f u| ≤ Cc*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) u a b ∂markLaw f u ∂markLaw f u| ≤ Cc*radiusR δ N)
    (hker : (∀ x : Pos, x ≠ 0 → ‖nearForce χ δ σ N x‖ ≤ (‖x‖^2)⁻¹) ∧
      (∀ x : Pos, 2*radiusR δ N < ‖x‖ → nearForce χ δ σ N x = 0))
    (hrow : ∀ i : Fin N, charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(W i).1-(W j).1‖ ∧ ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N),
          (‖(W i).1-(W j).1‖^2)⁻¹ ≤ Rrow) (hd : 0 < d) :
    charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0) ≤
      (O.card:ℝ)*(4*Cs*Rrow+8*Cc*radiusR δ N) := by
  have hR : 0 < radiusR δ N := radiusR_pos hN
  have hCc0 : 0 ≤ Cc := by
    by_contra hneg
    push_neg at hneg
    have h0 : 0 ≤ Cc*radiusR δ N := (abs_nonneg _).trans (hcent.1 0)
    linarith [mul_neg_of_neg_of_pos hneg hR]
  obtain ⟨h, hh⟩ : ∃ h : Fin N → Fin N → ℝ, ∀ i j, h i j =
      2*Cs*(if ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N then (‖(W i).1-(W j).1‖^2)⁻¹ else 0) + 3*Cc*radiusR δ N :=
    ⟨_, fun _ _ => rfl⟩
  have hsymm : ∀ i j, h i j = h j i := by
    intro i j
    rw [hh, hh, norm_sub_rev (W i).1 (W j).1]
  have hnn : ∀ i j, 0 ≤ h i j := by
    intro i j
    rw [hh]
    have hi : 0 ≤ (if ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N then (‖(W i).1-(W j).1‖^2)⁻¹ else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    linarith [mul_nonneg hCs0 hi, mul_nonneg hCc0 hR.le]
  have hpair : ∀ i j, d ≤ ‖(W i).1-(W j).1‖ →
      |centredScore f (nearForce χ δ σ N) u (W i) (W j)| ≤ h i j := by
    intro i j hdist
    rw [hh]
    have hx : (W i).1 - (W j).1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hdist
      linarith
    exact far_pair_bound δ σ χ f u Cs Cc hCs hker hcent hCs0 (W i) (W j) hx
  have hterm : ∀ i j, (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then
      |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0) ≤
      (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then h i j else 0) := by
    intro i j
    split_ifs with hA
    · exact hpair i j hA.2
    · exact le_rfl
  have hcomb := far_pair_comb O (fun i j => d ≤ ‖(W i).1-(W j).1‖)
    (fun i j => by rw [norm_sub_rev]) h hsymm hnn
  beta_reduce at hcomb
  have hrowb : ∀ i ∈ O, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (if d ≤ ‖(W i).1-(W j).1‖ then h i j else 0) ≤
      (N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N) := by
    intro i _
    have hNpos : (0:ℝ) < N := by exact_mod_cast i.pos
    have hsplit2 : ∀ j, (if d ≤ ‖(W i).1-(W j).1‖ then h i j else 0) =
        (if d ≤ ‖(W i).1-(W j).1‖ then 2*Cs*(if ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N then
          (‖(W i).1-(W j).1‖^2)⁻¹ else 0) else 0) +
        (if d ≤ ‖(W i).1-(W j).1‖ then 3*Cc*radiusR δ N else 0) := by
      intro j
      rw [hh]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hsplit2 j), Finset.sum_add_distrib]
    have hS : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(W i).1-(W j).1‖ ∧
        ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N), ((‖(W i).1-(W j).1‖^2)⁻¹) ≤ (N:ℝ)*Rrow := by
      have hr := hrow i
      calc _ = (N:ℝ) * (charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(W i).1-(W j).1‖ ∧
            ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N), ((‖(W i).1-(W j).1‖^2)⁻¹)) := by
            unfold charge; field_simp
        _ ≤ (N:ℝ)*Rrow := mul_le_mul_of_nonneg_left hr hNpos.le
    have hA : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if d ≤ ‖(W i).1-(W j).1‖ then
        2*Cs*(if ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N then (‖(W i).1-(W j).1‖^2)⁻¹ else 0) else 0) ≤
        2*Cs*((N:ℝ)*Rrow) := by
      have heq : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if d ≤ ‖(W i).1-(W j).1‖ then
          2*Cs*(if ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N then (‖(W i).1-(W j).1‖^2)⁻¹ else 0) else 0) =
          2*Cs * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(W i).1-(W j).1‖ ∧
            ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N), ((‖(W i).1-(W j).1‖^2)⁻¹) := by
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j ≠ i <;> by_cases h2 : d ≤ ‖(W i).1-(W j).1‖ <;>
          by_cases h3 : ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N <;> simp [h1, h2, h3]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hS (by linarith)
    have hB : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (if d ≤ ‖(W i).1-(W j).1‖ then
        3*Cc*radiusR δ N else 0) ≤ (N:ℝ)*(3*Cc*radiusR δ N) := by
      have h3 : 0 ≤ 3*Cc*radiusR δ N := mul_nonneg (mul_nonneg (by norm_num) hCc0) hR.le
      calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (3*Cc*radiusR δ N) :=
            Finset.sum_le_sum fun j _ => by split_ifs <;> linarith
        _ = ((Finset.univ.filter (fun j => j ≠ i)).card : ℝ) * (3*Cc*radiusR δ N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N:ℝ)*(3*Cc*radiusR δ N) := by
            apply mul_le_mul_of_nonneg_right _ h3
            have hc : (Finset.univ.filter (fun j => j ≠ i)).card ≤ N := by
              calc (Finset.univ.filter (fun j => j ≠ i)).card ≤ (Finset.univ : Finset (Fin N)).card :=
                    Finset.card_filter_le _ _
                _ = N := by simp
            exact_mod_cast hc
    have eq : (N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N) =
        2*Cs*((N:ℝ)*Rrow) + (N:ℝ)*(3*Cc*radiusR δ N) := by ring
    rw [eq]
    linarith
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  have hO : ∑ i ∈ O, (N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N) =
      (O.card:ℝ) * ((N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hfin : charge N * ((N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N)) =
      2*Cs*Rrow + 3*Cc*radiusR δ N := by
    have hNpos : (N:ℝ) ≠ 0 := by
      have : (0:ℝ) < N := by exact_mod_cast hN
      exact this.ne'
    unfold charge; field_simp
  calc charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0)
      ≤ charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then h i j else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
          hcharge
    _ ≤ charge N * (2 * ∑ i ∈ O, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (if d ≤ ‖(W i).1-(W j).1‖ then h i j else 0)) := mul_le_mul_of_nonneg_left hcomb hcharge
    _ ≤ charge N * (2 * ∑ i ∈ O, (N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hrowb i hi)
          (by norm_num)) hcharge
    _ = 2 * (O.card:ℝ) * (charge N * ((N:ℝ)*(2*Cs*Rrow + 3*Cc*radiusR δ N))) := by
        rw [hO]; ring
    _ = 2 * (O.card:ℝ) * (2*Cs*Rrow + 3*Cc*radiusR δ N) := by rw [hfin]
    _ ≤ (O.card:ℝ)*(4*Cs*Rrow+8*Cc*radiusR δ N) := by
        have : 0 ≤ (O.card:ℝ)*(Cc*radiusR δ N) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCc0 hR.le)
        nlinarith [this]

end RepulsiveChaos.RestartRest

module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section7.Proofs.TupleTrim
public import ChaosF.Section4.Proofs.MissPath
public import ChaosF.Section4.Proofs.RatioPrefix
public import ChaosF.Section3.Proofs.SparseCells

/-! # From small-pair matchings to counts of participants -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7 Classical

private theorem out_small_degree_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hs : I.Scales) (hd : I.d = scd1 N) :
    scSigma N ≤ I.d ∧ (N:ℝ)*I.h*I.d^2 ≤ 1 := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have h₁ : I.h ≤ sch1 N := by
    rcases hs with he | he | he
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    · exact he.1.le
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  rw [hd]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta]),by
    calc
      _ ≤ (N:ℝ)*sch1 N*(scd1 N)^2 := by gcongr
      _ ≤ 1 := by
        unfold sch1 scd1 powScale
        rw [← Real.rpow_mul_natCast hn₀.le]
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (N:ℝ)]
        rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])⟩

theorem out_small_ball_det {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (Λ : ℝ) (hΛ : 1≤Λ) (hs : I.Scales)
    (hd : I.d=scd1 N) (hvel : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2)
    (hdegree : ∀ i ∈ S, ∀ y ∈ Icc I.d I.h, ∀ u : ℝ, y / I.h ≤ u →
      (((S.erase i).filter fun k => I.pr E b (Z i) (Z k) ≤ y ∧
        ‖(Z i).2 - (Z k).2‖ ≤ u).card : ℝ) ≤ Λ * (1 + N * I.h * y ^ 2 * u ^ 4))
    (hmatch : ∀ x : Pos, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
      (∀ e, (∀ j, M e j ∈ S) ∧ Small E I b (Z (M e 0)) (Z (M e 1)) ∧
        ‖(Z (M e 0)).1-x‖ ≤ logScale N^3*I.h) → (k:ℝ) ≤ Λ) :
    ∀ x : Pos, ((S.filter fun i => ‖(Z i).1 - x‖ ≤ logScale N ^ 3 * I.h ∧
      ∃ j ∈ S, j ≠ i ∧ Small E I b (Z i) (Z j)).card : ℝ) ≤ 100*Λ^2*logScale N^8 := by
  intro x
  let P (i j : Fin N) := Small E I b (Z i) (Z j)
  let V (i : Fin N) := ‖(Z i).1 - x‖ ≤ logScale N^3*I.h
  let T : Finset (Fin 2 → Fin N) := Finset.univ.filter fun q =>
    q 0 ∈ S ∧ q 1 ∈ S ∧ q 0 ≠ q 1 ∧ P (q 0) (q 1) ∧ V (q 0)
  have hcap (A : Finset (Fin 2 → Fin N)) (hA : A ⊆ T)
      (hdis : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → ∀ i j, t i ≠ u j) : A.card ≤ ⌊Λ⌋₊ := by
    let M (e : Fin A.card) := (A.equivFin.symm e).val
    have hm (e : Fin A.card) : M e ∈ A := (A.equivFin.symm e).property
    have ht (e : Fin A.card) := (Finset.mem_filter.mp (hA (hm e))).2
    have hi : Function.Injective M := fun _ _ h => A.equivFin.symm.injective (Subtype.ext h)
    apply Nat.le_floor
    refine hmatch x A.card M ?_ (fun e => ⟨?_,(ht e).2.2.2⟩)
    · rintro ⟨e,i⟩ ⟨f,j⟩ heq
      have hef : e = f := by
        by_contra hne
        exact hdis _ (hm e) _ (hm f) (fun h => hne (hi h)) i j heq
      subst f
      have hij : i = j := by
        have hn := (ht e).2.2.1
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hn heq).elim
        · exact (hn heq.symm).elim
        · rfl
      subst j
      rfl
    · intro j
      fin_cases j
      · exact (ht e).1
      · exact (ht e).2.1
  obtain ⟨⟨O,hO,hcover⟩,_⟩ := tuple_trim_proof 2 ⌊Λ⌋₊ T (by decide) hcap
  let l := logScale N
  let C (i : Fin N) := (S.erase i).filter fun j =>
    I.pr E b (Z i) (Z j) ≤ I.d ∧ ‖(Z i).2-(Z j).2‖ ≤ 2*l^2
  let A := S.filter fun i => V i ∧ ∃ j ∈ S, j ≠ i ∧ P i j
  obtain ⟨hσ,hhN⟩ := out_small_degree_scale hN I hs hd
  have hl : 1 ≤ l := st_logScale_one hN
  have hl₈ : 1 ≤ l^8 := one_le_pow₀ hl
  have hΛ₀ : 0 ≤ Λ := by linarith
  have hadj (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hn : j ≠ i) (hp : P i j) : j ∈ C i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,hj⟩,hp.trans hσ,?_⟩
    exact (norm_sub_le (Z i).2 (Z j).2).trans (by dsimp [l]; linarith [hvel i hi,hvel j hj])
  have hsub : A ⊆ (O ∩ S).biUnion fun i => insert i (C i) := by
    intro i hi
    obtain ⟨hiS,hiV,j,hjS,hji,hp⟩ := Finset.mem_filter.mp hi
    let q : Fin 2 → Fin N := ![i,j]
    have hq : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiS,hjS,hji.symm,hp,hiV⟩
    obtain ⟨j',hj'⟩ := hcover q hq
    fin_cases j'
    · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_inter.mpr ⟨hj',hiS⟩,Finset.mem_insert_self _ _⟩
    · have hp' : P j i := by
        change I.pr E b (Z j) (Z i) ≤ scSigma N
        rw [ratio_pr_symm]
        exact hp
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_inter.mpr ⟨hj',hjS⟩,
        Finset.mem_insert_of_mem (hadj j i hjS hiS hji.symm hp')⟩
  obtain ⟨hh,_,_,hdh,_⟩ := miss_step_scales I hN hs
  have hc (i : Fin N) (hi : i ∈ S) : ((insert i (C i)).card:ℝ) ≤ 18*Λ*l^8 := by
    have hu : I.d / I.h ≤ 2*l^2 :=
      ((div_le_one hh).mpr hdh).trans (by nlinarith only [hl,sq_nonneg (l-1)])
    have hC := hdegree i hi I.d ⟨le_rfl,hdh⟩ (2*l^2) hu
    have hmul := mul_le_mul_of_nonneg_right hhN (show 0 ≤ (2*l^2)^4 by positivity)
    have hcard : ((insert i (C i)).card:ℝ) ≤ (C i).card + 1 := by
      exact_mod_cast Finset.card_insert_le i (C i)
    refine hcard.trans ((add_le_add (show ((C i).card:ℝ) ≤ _ from hC) le_rfl).trans ?_)
    have htmp : Λ*(1+N*I.h*I.d^2*(2*l^2)^4) + 1 ≤ Λ*(1+16*l^8)+1 := by
      have he : (2*l^2)^4 = 16*l^8 := by ring
      rw [he] at hmul ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmul.trans_eq (one_mul _))) hΛ₀) le_rfl
    refine htmp.trans ?_
    have hbig := mul_le_mul_of_nonneg_right hΛ (show 0 ≤ l^8 by positivity)
    have hbig' := le_mul_of_one_le_right hΛ₀ hl₈
    nlinarith
  have hOR : (O.card:ℝ) ≤ 2*Λ :=
    (by exact_mod_cast hO : (O.card:ℝ) ≤ 2*(⌊Λ⌋₊:ℝ)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hΛ₀) (by norm_num))
  change (A.card:ℝ) ≤ _
  calc
    _ ≤ ∑ i ∈ O ∩ S, ((insert i (C i)).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ O ∩ S, 18*Λ*l^8 := Finset.sum_le_sum fun i hi => hc i (Finset.mem_inter.mp hi).2
    _ = ((O ∩ S).card:ℝ)*(18*Λ*l^8) := by simp [nsmul_eq_mul]
    _ ≤ (2*Λ)*(18*Λ*l^8) := mul_le_mul_of_nonneg_right
      ((by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
        ((O ∩ S).card:ℝ) ≤ O.card).trans hOR) (by positivity)
    _ = 36*Λ^2*l^8 := by ring
    _ ≤ _ := by gcongr; norm_num

end ChaosF.Proofs

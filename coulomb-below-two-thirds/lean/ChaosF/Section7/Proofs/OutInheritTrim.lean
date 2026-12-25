module

public import ChaosF.Section7.Proofs.OutInheritSquare

/-! Pointwise inherited errors after discarding the large square deviations. -/

@[expose] public section

namespace ChaosF.Proofs

open S7 Set Finset

private lemma out_inherit_trim_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N) (l' : ℝ)
    (hd : I.d = scd1 N)
    (hs : (I.h = scHm N ∧ l' = scH N) ∨ (I.h = sch1 N ∧ l' = scHm N))
    (hP : likelihoodScale N * (I.h / scH N) ≤ I.P) :
    I.h ^ 4 / l' ≤ ((N : ℝ) ^ (-(1000 * eta)) * I.d) ^ 2 * I.P := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP (sq_nonneg _))
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  rw [hd]
  rcases hs with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;>
    rw [hh] <;>
    simp only [scH, scHm, sch1, scd1, likelihoodScale, powScale, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_sub hp, ← Real.rpow_add hp] <;>
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

private lemma out_inherit_trim_count {ι : Type*} (S : Finset ι) (f : ι → ℝ) {r A : ℝ}
    (hr : 0 < r) (hs : ∑ i ∈ S, f i ^ 2 ≤ A * (r ^ 2)) :
    ((S.filter fun i => r < f i).card : ℝ) ≤ A := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  calc
    _ = ∑ _i ∈ S.filter (fun i => r < f i), r ^ 2 := by simp
    _ ≤ ∑ i ∈ S.filter (fun i => r < f i), f i ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ hr.le (mem_filter.mp hi).2.le 2
    _ ≤ ∑ i ∈ S, f i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hs

theorem out_inherit_trim (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z →
      ∀ (I : Step N) (U : Finset (Fin N)) (l' : ℝ), I.InTime T → I.d = scd1 N →
      ((I.h = scHm N ∧ l' = scH N) ∨ (I.h = sch1 N ∧ l' = scHm N)) →
      likelihoodScale N * (I.h / scH N) ≤ I.P →
      ∀ (n : ℕ) (sub : ℕ → Step N) (S : ℕ → Finset (Fin N)), 1 ≤ n →
        (n : ℝ) * l' ≤ 4 * I.h → (sub 0).a = I.a → (sub (n - 1)).b = I.b →
        (∀ k < n - 1, (sub k).b = (sub (k + 1)).a) →
        ∑ k ∈ range n, (sub k).P ≤ Cl * logScale N ^ ml * I.P →
        (∀ k < n, (sub k).h = l' ∧ scd1 N ≤ (sub k).d ∧ (sub k).InTime T ∧
          U ⊆ (sub k).J ∧ (sub k).IsList Z (Cl * logScale N ^ ml) m₁ (S k) ∧
          ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S k, ∀ u ∈ Icc (sub k).a (sub k).b,
            ‖(sub k).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S k, s i ^ 2 ≤ Cl * logScale N ^ ml * l') →
        ∃ S₀ : Finset (Fin N), (∀ k < n, S₀ ⊆ S k) ∧ (S₀ᶜ.card : ℝ) ≤ C * logScale N ^ m * I.P ∧
          ∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ∀ back,
            ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ (N : ℝ) ^ (-c) * I.d / 2 := by
  classical
  obtain ⟨C, hC, m, N₀, h⟩ := out_inherit_square T pad Cf cf Cl ml m₁
  refine ⟨1000 * eta, 9 * C, by norm_num [eta], by positivity, m, N₀, ?_⟩
  intro E hE hT N hN₀ hN Z hZ I U l' ht hd hsc hP n sub S hn hnl ha hb hj hp hlocal
  obtain ⟨S₁, hsub, hcard, hbnd⟩ :=
    h E hE hT N hN₀ hN Z hZ I U l' ht hd hsc hP n sub S hn hnl ha hb hj hp hlocal
  choose s hpos hsq using hbnd
  let A := C * logScale N ^ m
  let r := (N : ℝ) ^ (-(1000 * eta)) * I.d / 2
  have hn' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd' : 0 < I.d := by rw [hd]; exact Real.rpow_pos_of_pos hn' _
  have hr : 0 < r := div_pos (mul_pos (Real.rpow_pos_of_pos hn' _) hd') (by norm_num)
  have hA : 0 ≤ A := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (st_logScale_one hN)) _)
  have hscale := out_inherit_trim_scale hN I l' hd hsc hP
  let Bad (b : Bool) := S₁.filter (fun i => r < s b i)
  have hbad (b : Bool) : ((Bad b).card : ℝ) ≤ 4 * A * I.P := by
    apply out_inherit_trim_count S₁ (s b) hr
    refine (hsq b).trans ((mul_le_mul_of_nonneg_left hscale hA).trans_eq ?_)
    dsimp only [r]
    ring
  let S₀ := S₁ \ (Bad false ∪ Bad true)
  have hS₀ : S₀ ⊆ S₁ := sdiff_subset
  have hcomp : S₀ᶜ = S₁ᶜ ∪ (Bad false ∪ Bad true) := by
    ext i
    simp only [S₀, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine ⟨S₀, fun k hk => hS₀.trans (hsub k hk), ?_, ?_⟩
  · rw [hcomp]
    have hu (X Y : Finset (Fin N)) : ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + Y.card := by
      exact_mod_cast card_union_le X Y
    calc
      _ ≤ (S₁ᶜ.card : ℝ) + ((Bad false ∪ Bad true).card : ℝ) := hu _ _
      _ ≤ A * I.P + (4 * A * I.P + 4 * A * I.P) :=
        add_le_add hcard ((hu _ _).trans (add_le_add (hbad false) (hbad true)))
      _ = _ := by dsimp [A]; ring
  · intro i hi u hu b
    apply (hpos b i (hS₀ hi) u hu).trans
    apply le_of_not_gt
    intro hbad'
    have hmem : i ∈ Bad b := mem_filter.mpr ⟨hS₀ hi, hbad'⟩
    apply (mem_sdiff.mp hi).2
    cases b
    · exact mem_union_left _ hmem
    · exact mem_union_right _ hmem

end ChaosF.Proofs

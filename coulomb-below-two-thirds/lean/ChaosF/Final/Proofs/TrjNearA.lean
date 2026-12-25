module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Section3.Proofs.RegSystemVirial

/-! # Part F, `trj_near` N1: the virial bound on one closed set of labels (prefix `trn_`)

* `trn_coreForce_far`: for `‖x‖ ≥ ε` the kernel is `‖x‖⁻³ • x` (the cutoff vanishes at `r ≥ 1`).
* `trn_split`: the sum over `j ≠ i` splits into the sum over `A` and over the complement of `A`.
* `trn_sep`: a set `A` closed under the contact graph of a step is separated from its complement
  by more than `I.d` at all times of the step. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

theorem trn_coreForce_far {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : ε ≤ ‖x‖) :
    coreForce ζ ε x = (‖x‖ ^ 3)⁻¹ • x := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr : 1 ≤ ‖x‖ / ε := (one_le_div hε).2 hx
  have hz : ζ (‖x‖ / ε) = 0 := hζ.zero_of_ge _ hr
  have hcp : coreProfile ζ (‖x‖ / ε) = (‖x‖ / ε) ^ (-2 : ℝ) := by
    unfold coreProfile
    rw [hz]
    ring
  have h2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg hε.le, Real.rpow_two]
  have h3 : (‖x‖ / ε) ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ * ε ^ 2 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, div_pow]
    field_simp
  rw [coreForce, if_neg hx0, hcp, h2, h3, smul_smul]
  congr 1
  field_simp

theorem trn_split {N : ℕ} {M : Type*} [AddCommMonoid M] (A : Finset (Fin N)) (i : Fin N) (hi : i ∈ A)
    (g : Fin N → M) :
    ∑ j ∈ univ.erase i, g j = ∑ j ∈ A.erase i, g j + ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A), g j := by
  have h1 := Finset.sum_filter_add_sum_filter_not (univ.erase i) (fun j => j ∈ A) g
  have e1 : (univ.erase i).filter (fun j => j ∈ A) = A.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  have e2 : (univ.erase i).filter (fun j => ¬ (j ∈ A)) = (univ : Finset (Fin N)).filter (fun j => j ∉ A) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · intro h
      exact h.2
    · intro h
      refine ⟨?_, h⟩
      intro e
      exact h (by rw [e]; exact hi)
  rw [e1, e2] at h1
  exact h1.symm

theorem trn_sep {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → Config N) (A : Finset (Fin N))
    (hA : ∀ l ∈ A, I.comp Z l ⊆ A) :
    ∀ l ∈ A, ∀ k ∉ A, ∀ u ∈ Icc I.a I.b, I.d < ‖(Z u l).1 - (Z u k).1‖ := by
  intro l hl k hk u hu
  by_contra hcon
  rw [not_lt] at hcon
  have hlk : l ≠ k := fun e => hk (by rw [← e]; exact hl)
  have hadj : (I.graph Z).Adj l k := by
    unfold ChaosF.Step.graph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hlk, Or.inl ⟨u, hu, hcon⟩⟩
  have hreach : (I.graph Z).Reachable l k := hadj.reachable
  have hmem : k ∈ I.comp Z l := by
    unfold ChaosF.Step.comp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hreach
  exact hk (hA l hl hmem)

theorem trn_norm_far {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : ε ≤ ‖x‖) :
    ‖coreForce ζ ε x‖ = (‖x‖ ^ 2)⁻¹ := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hε hx
  rw [trn_coreForce_far hζ hε hx, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hxpos.le]
  field_simp

theorem trn_hasDerivAt_fst {g : ℝ → Phase} {g' : Phase} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun u => (g u).1) g'.1 x :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h

theorem trn_hasDerivAt_snd {g : ℝ → Phase} {g' : Phase} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun u => (g u).2) g'.2 x :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h

theorem trn_contAt_sum {ι X M : Type*} [DecidableEq ι] [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (S : Finset ι) (f : ι → X → M) (x : X)
    (h : ∀ j ∈ S, ContinuousAt (f j) x) : ContinuousAt (fun y => ∑ j ∈ S, f j y) x := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem trn_contOn_sum {ι X M : Type*} [DecidableEq ι] [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {T : Set X} (S : Finset ι) (f : ι → X → M)
    (h : ∀ j ∈ S, ContinuousOn (f j) T) : ContinuousOn (fun y => ∑ j ∈ S, f j y) T := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem trn_virial : ∃ C : ℝ, 0 < C ∧
    ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 1 ≤ N)
    (Z : ℝ → Config N) (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1)
    (A : Finset (Fin N)) (k : ℕ) (hk : 1 ≤ k) (hAk : (A.card : ℝ) ≤ k)
    (a b : ℝ) (hab : a ≤ b) (d Cf : ℝ) (hCf : 0 ≤ Cf) (hεd : ε ≤ d)
    (hsep : ∀ l ∈ A, ∀ j ∉ A, ∀ u ∈ Icc a b, d < ‖(Z u l).1 - (Z u j).1‖)
    (hfar : ∀ u ∈ Icc a b, ∀ l ∈ A, ∑ j ∈ univ.erase l, charge N / max d ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤ Cf),
    (∫ u in a..b, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) ≤
      C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) + k * ((k : ℝ) * Cf * (b - a))) := by
  obtain ⟨C, hC, hvir⟩ := sv_projected_virial
  refine ⟨C, hC, ?_⟩
  intro ζ hζ ε hε N hN Z hZ hdist A k hk hAk a b hab d Cf hCf hεd hsep hfar
  have ht0 : 0 ≤ b - a := sub_nonneg.2 hab
  have hmemI : ∀ s ∈ Icc (0 : ℝ) (b - a), a + s ∈ Icc a b :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- derivatives of the shifted path
  have hd1 : ∀ i : Fin N, ∀ s : ℝ, HasDerivAt (fun u => (Z (a + u) i).1) (Z (a + s) i).2 s := by
    intro i s
    have h := HasDerivAt.comp_const_add a s (hasDerivAt_pi.1 (hZ (a + s)) i)
    exact trn_hasDerivAt_fst h
  have hd2 : ∀ i : Fin N, ∀ s : ℝ, HasDerivAt (fun u => (Z (a + u) i).2)
      (charge N • ∑ j ∈ univ.erase i, coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)) s := by
    intro i s
    have h := HasDerivAt.comp_const_add a s (hasDerivAt_pi.1 (hZ (a + s)) i)
    exact trn_hasDerivAt_snd h
  -- the exterior acceleration of the labels of `A`
  have hcontX : ∀ i j : Fin N, ∀ s : ℝ, ContinuousAt (fun u => (Z (a + u) i).1 - (Z (a + u) j).1) s :=
    fun i j s => ((hd1 i s).sub (hd1 j s)).continuousAt
  have hformE : ∀ i ∈ A, ∀ s ∈ Icc (0 : ℝ) (b - a),
      charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A), coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1) =
      charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A), (‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 3)⁻¹ •
        ((Z (a + s) i).1 - (Z (a + s) j).1) := by
    intro i hi s hs
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∉ A := (Finset.mem_filter.1 hj).2
    exact trn_coreForce_far hζ hε (le_of_lt (lt_of_le_of_lt hεd (hsep i hi j hj' (a + s) (hmemI s hs))))
  -- continuity of the exterior acceleration on the interval
  have hext : ∀ i ∈ A, ContinuousOn (fun s => charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
      coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)) (Icc 0 (b - a)) := by
    intro i hi
    refine ContinuousOn.congr ?_ (fun s hs => hformE i hi s hs)
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have hS : ContinuousAt (fun s => ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
        (‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 3)⁻¹ • ((Z (a + s) i).1 - (Z (a + s) j).1)) s := by
      refine trn_contAt_sum _ _ _ fun j hj => ?_
      have hj' : j ∉ A := (Finset.mem_filter.1 hj).2
      have hgt := hsep i hi j hj' (a + s) (hmemI s hs)
      have hxpos : 0 < ‖(Z (a + s) i).1 - (Z (a + s) j).1‖ := lt_of_lt_of_le hε (le_of_lt (lt_of_le_of_lt hεd hgt))
      have hne : ‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 3 ≠ 0 := by positivity
      exact ContinuousAt.smul (ContinuousAt.inv₀ ((hcontX i j s).norm.pow 3) hne) (hcontX i j s)
    exact hS.const_smul (charge N)
  -- the bound on the exterior acceleration
  have hbd : ∀ s ∈ Icc (0 : ℝ) (b - a), ∀ i ∈ A, ‖charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
      coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)‖ ≤ Cf := by
    intro s hs i hi
    have hc0 : 0 ≤ charge N := by unfold charge; positivity
    have hterm : ∀ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
        ‖coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)‖ = (‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 2)⁻¹ := by
      intro j hj
      exact trn_norm_far hζ hε (le_of_lt (lt_of_le_of_lt hεd (hsep i hi j (Finset.mem_filter.1 hj).2 (a + s) (hmemI s hs))))
    have hsub : (univ : Finset (Fin N)).filter (fun j => j ∉ A) ⊆ univ.erase i := by
      intro j hj
      rw [Finset.mem_erase]
      exact ⟨fun e => (Finset.mem_filter.1 hj).2 (by rw [e]; exact hi), Finset.mem_univ _⟩
    have hterm2 : ∀ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
        charge N * (‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 2)⁻¹ =
          charge N / max d ‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 2 := by
      intro j hj
      have hgt := hsep i hi j (Finset.mem_filter.1 hj).2 (a + s) (hmemI s hs)
      rw [max_eq_right hgt.le]
      ring
    rw [norm_smul, Real.norm_of_nonneg hc0]
    calc charge N * ‖∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
          coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)‖
        ≤ charge N * ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
            (‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hc0
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl hterm
      _ = ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
            charge N / max d ‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hterm2
      _ ≤ ∑ j ∈ univ.erase i, charge N / max d ‖(Z (a + s) i).1 - (Z (a + s) j).1‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j _ _
          positivity
      _ ≤ Cf := hfar (a + s) (hmemI s hs) i hi
  -- the Sparse system on `[0, b - a]`
  have hsys : Sparse.IsSystem ζ ε A 0 (b - a) (fun u => Z (a + u))
      (fun u i => charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
        coreForce ζ ε ((Z (a + u) i).1 - (Z (a + u) j).1)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s _ i _ j _ hij
      exact hdist (a + s) i j hij
    · intro i _ s _
      exact (hd1 i s).hasDerivWithinAt
    · intro i hi s _
      have h := hd2 i s
      rw [trn_split A i hi (fun j => coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)), smul_add] at h
      exact h.hasDerivWithinAt
    · intro i hi
      exact hext i hi
  -- the virial bound of `sv_projected_virial`, with `g = 0`
  have key := hvir ζ hζ hε hN A k hk hAk (t := b - a) ht0 (fun u => Z (a + u))
    (fun u i => charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
      coreForce ζ ε ((Z (a + u) i).1 - (Z (a + u) j).1)) hsys (fun _ => (0 : Pos)) continuousOn_const
  have hcontF : ContinuousOn (fun u => ∑ i ∈ A, ‖(charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
      coreForce ζ ε ((Z (a + u) i).1 - (Z (a + u) j).1)) - (0 : Pos)‖) (Icc 0 (b - a)) := by
    apply trn_contOn_sum
    intro i hi
    exact ((hext i hi).sub continuousOn_const).norm
  have hJ : ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖(charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
      coreForce ζ ε ((Z (a + u) i).1 - (Z (a + u) j).1)) - (0 : Pos)‖ ≤ (b - a) * ((k : ℝ) * Cf) := by
    have hconst : ∫ u in (0 : ℝ)..(b - a), ((k : ℝ) * Cf) = (b - a) * ((k : ℝ) * Cf) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on ht0
    · exact hcontF.intervalIntegrable_of_Icc ht0
    · exact intervalIntegrable_const
    · intro s hs
      calc ∑ i ∈ A, ‖(charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
            coreForce ζ ε ((Z (a + s) i).1 - (Z (a + s) j).1)) - (0 : Pos)‖
          ≤ ∑ i ∈ A, Cf := Finset.sum_le_sum fun i hi => by
            rw [sub_zero]
            exact hbd s hs i hi
        _ = (A.card : ℝ) * Cf := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * Cf := mul_le_mul_of_nonneg_right hAk hCf
  -- shift back to `[a, b]`
  have hsh : ∫ x in (0 : ℝ)..(b - a), (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      charge N * ‖coreForce ζ ε ((Z (a + x) i).1 - (Z (a + x) j).1)‖) =
      ∫ u in a..b, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ := by
    rw [intervalIntegral.integral_comp_add_left (fun x => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      charge N * ‖coreForce ζ ε ((Z x i).1 - (Z x j).1)‖) a]
    rw [add_zero, add_sub_cancel]
  rw [← hsh]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hJ' : (k : ℝ) * ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖(charge N • ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
      coreForce ζ ε ((Z (a + u) i).1 - (Z (a + u) j).1)) - (0 : Pos)‖ ≤ (k : ℝ) * ((b - a) * ((k : ℝ) * Cf)) :=
    mul_le_mul_of_nonneg_left hJ hk0
  calc _ ≤ _ := key
    _ ≤ C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (k : ℝ) * ((b - a) * ((k : ℝ) * Cf))) := by
        exact mul_le_mul_of_nonneg_left (by linarith [hJ']) hC.le
    _ = C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (k : ℝ) * ((k : ℝ) * Cf * (b - a))) := by ring

end ChaosF.Proofs

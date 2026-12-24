module

public import ChaosF.Section3.Proofs.MkDataA
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.MixedDefs
public import ChaosF.Section2.Virial

/-! # Part F, Section 3: the data of the work estimates on a prefix (FILE MkDataB, prefix `mk_`)

`mk_data`: on a prefix `(n,t)` of a history, the fixed set `A = before n` with the entry times `H.entry` and the physical path `D.γ` satisfies
`Work.Data` for the parameters `⟨W, ε, k, 2 Hs W/ε, 0⟩`, with the constants of `regular_bounds` (`RegK`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Powers of `N` absorb constants (`N^δ ≥ K` for large `N`). -/
lemma mk_absorb (K δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ δ := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- Monotonicity of powers of `N ≥ 1` in the exponent. -/
lemma mk_rpow_le {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

/-- An integral comparison on `[a,b]` (`a ≤ b`) with an upper function which is interval integrable and a nonnegative lower function. -/
lemma mk_int_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf0 : ∀ u, 0 ≤ f u)
    (hg : IntervalIntegrable g volume a b) (h : ∀ u ∈ Ioo a b, f u ≤ g u) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ b := by
    simp [ae_iff]
  refine integral_mono_of_nonneg (ae_of_all _ hf0)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hmem hu
  exact h u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩

/-- The norm of the acceleration of a label of `S` by the labels outside `S` is at most the sum of the pair forces to them. -/
lemma mk_acc_le (ζ : ℝ → ℝ) (ε : ℝ) (S : Finset (Fin N)) (Z : Config N) {i : Fin N} (hi : i ∈ S) :
    ‖Work.acc ζ ε S Z i‖ ≤ ∑ l ∈ Finset.univ.filter (fun l => l ∉ S), Sparse.pairF ζ ε Z i l := by
  have hs : Finset.univ.filter (fun l : Fin N => l ∉ S ∧ l ≠ i) = Finset.univ.filter (fun l => l ∉ S) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fun e => h (by rw [e]; exact hi)⟩
  have hc : 0 ≤ charge N := sv_charge_nonneg N
  unfold Work.acc Sparse.pairF
  rw [hs, norm_smul, Real.norm_of_nonneg hc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc

/-- The current set of a time `u < t` on a prefix `(n,t)` lies in the final set `before n`. -/
lemma mk_cur_sub (D : Block N) (H : Entries N) (hH : H.IsHistory D) {n : ℕ} {t u : ℝ}
    (hc : H.Current D n t) (hut : u < t) : H.cur D u ⊆ H.before D n := by
  intro x hx
  obtain ⟨-, -, -, -, hcn⟩ := hc
  unfold Entries.cur at hx
  unfold Entries.before
  rcases Finset.mem_union.1 hx with hO | hb
  · exact Finset.mem_union_left _ hO
  · obtain ⟨i, hi, hxg⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨hil, hti⟩ := Finset.mem_filter.1 hi
    have hil' : i < H.len := Finset.mem_range.1 hil
    by_cases hin : i < n
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (lt_min hin hil'), hxg⟩)
    · push_neg at hin
      have hnl : n < H.len := lt_of_le_of_lt hin hil'
      have h1 := hH.mono n i hin hil'
      have h2 := hcn hnl
      exfalso
      linarith

/-- Interval integrability of sums over indices with measurable predicates of continuous functions. -/
lemma mk_integrable_ind {a b : ℝ} (F : ℝ → Fin N → Fin N → ℝ) (P : ℝ → Fin N → Fin N → Prop)
    [∀ u i l, Decidable (P u i l)]
    (hF : ∀ i l, ContinuousOn (fun u => F u i l) (Icc a b))
    (hP : ∀ i l, MeasurableSet (Icc a b ∩ {u | P u i l})) :
    IntegrableOn (fun u => ∑ i : Fin N, ∑ l : Fin N, if P u i l then F u i l else 0) (Icc a b) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ?_
  have hI : IntegrableOn (fun u => F u i l) (Icc a b) volume := ContinuousOn.integrableOn_Icc (hF i l)
  have h1 := hI.indicator (hP i l)
  refine h1.congr_fun ?_ measurableSet_Icc
  intro u hu
  by_cases h : P u i l <;> simp [Set.indicator, h, hu]

/-- The sum over the current set and its complement, written with indicators. -/
lemma mk_cur_sum_eq (D : Block N) (H : Entries N) (u : ℝ) :
    ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j =
      ∑ i : Fin N, ∑ j : Fin N, if (i ∈ H.cur D u ∧ j ∉ H.cur D u) then D.F u i j else 0 := by
  have hs : ∀ g : Fin N → ℝ, ∑ i ∈ H.cur D u, g i = ∑ i : Fin N, if i ∈ H.cur D u then g i else 0 := by
    intro g
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ H.cur D u
  · simp [hi, Finset.sum_filter]
  · simp [hi]

/-- The measurability of the pairs predicate `i ∈ cur u ∧ j ∉ cur u`. -/
lemma mk_pair_meas (D : Block N) (H : Entries N) (i j : Fin N) :
    MeasurableSet (Icc (0 : ℝ) D.tf ∩ {u | i ∈ H.cur D u ∧ j ∉ H.cur D u}) := by
  have e : {u | i ∈ H.cur D u ∧ j ∉ H.cur D u} = {u | i ∈ H.cur D u} ∩ {u | j ∈ H.cur D u}ᶜ := by
    ext u; simp
  rw [e]
  exact measurableSet_Icc.inter ((mem_cur_meas D H i).inter (mem_cur_meas D H j).compl)

/-- The whole system restricted to `[0,t]`, with zero exterior acceleration (`Work.Data.system`). -/
lemma mk_sys_univ (D : Block N) (hD : D.Physical T pad f) {t : ℝ} (htf : t ≤ D.tf) :
    Sparse.IsSystem D.ζ D.ε Finset.univ 0 t D.γ (fun _ _ => 0) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 D.tf := Icc_subset_Icc_right htf
  have h := hD.system
  exact ⟨fun s hs i hi j hj hij => h.distinct s (hsub hs) i hi j hj hij,
    fun i hi s hs => (h.position i hi s (hsub hs)).mono hsub,
    fun i hi s hs => (h.velocity i hi s (hsub hs)).mono hsub,
    fun i _ => continuousOn_const⟩

/-- The acceleration of one label by all the others is at most `8 ε⁻²` (`coreForce_le_softened`). -/
lemma mk_force_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) (Z : Config N) (i : Fin N) :
    ‖charge N • ∑ j ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ 8 / ε ^ 2 := by
  have hc0 : 0 ≤ charge N := sv_charge_nonneg N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcN : charge N * (N : ℝ) = 1 := by
    unfold charge
    have : (0 : ℝ) < N := by linarith
    field_simp
  have hterm : ∀ j : Fin N, ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ 8 / ε ^ 2 := fun j =>
    (coreForce_le_softened ζ hζ hε _).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hε.le (le_add_of_nonneg_right (norm_nonneg _)) 2))
  have hsum : ‖∑ j ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ ((N : ℝ) - 1) * (8 / ε ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
    rfl
  rw [norm_smul, Real.norm_of_nonneg hc0]
  calc charge N * ‖∑ j ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z j).1)‖
      ≤ charge N * (((N : ℝ) - 1) * (8 / ε ^ 2)) := mul_le_mul_of_nonneg_left hsum hc0
    _ ≤ charge N * ((N : ℝ) * (8 / ε ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 / ε ^ 2 := by rw [← mul_assoc, hcN, one_mul]

/-- The exterior integral of the fixed set is at most the integral `extU` of the pair forces leaving it. -/
lemma mk_ext_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htf : t ≤ D.tf) :
    ∫ u in (0 : ℝ)..t, ∑ i ∈ H.before D n, ‖Work.acc D.ζ D.ε (H.before D n) (D.γ u) i‖ ≤ H.extU D n t := by
  have hcont : ContinuousOn (fun u => ∑ i ∈ H.before D n,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.before D n), D.F u i j) (Icc 0 D.tf) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => phys_F D hD hN i j))
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right htf
  unfold Entries.extU
  refine mk_int_le ht0 (fun u => Finset.sum_nonneg fun i _ => norm_nonneg _)
    (ContinuousOn.intervalIntegrable (μ := volume) (hcont.mono hsub)) (fun u _ => ?_)
  exact Finset.sum_le_sum fun i hi => mk_acc_le D.ζ D.ε (H.before D n) (D.γ u) hi

/-- The exterior integral of the current set is at most the integral `extB`. -/
lemma mk_extB_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    (n : ℕ) {t : ℝ} (hc : H.Current D n t) (ht0 : 0 ≤ t) (htf : t ≤ D.tf) :
    ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members (H.before D n) (H.entry D) u,
      ‖Work.acc D.ζ D.ε (Sparse.members (H.before D n) (H.entry D) u) (D.γ u) i‖ ≤ H.extB D t := by
  have hint : IntervalIntegrable (fun u => ∑ i : Fin N, ∑ j : Fin N,
      if (i ∈ H.cur D u ∧ j ∉ H.cur D u) then D.F u i j else 0) volume 0 t := by
    have hI := mk_integrable_ind (a := 0) (b := D.tf) (fun u i j => D.F u i j)
      (fun u i j => i ∈ H.cur D u ∧ j ∉ H.cur D u) (fun i j => phys_F D hD hN i j)
      (fun i j => mk_pair_meas D H i j)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact hI.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htf))
  have hB : H.extB D t = ∫ u in (0 : ℝ)..t, ∑ i : Fin N, ∑ j : Fin N,
      (if (i ∈ H.cur D u ∧ j ∉ H.cur D u) then D.F u i j else 0) := by
    unfold Entries.extB
    simp only [mk_cur_sum_eq]
  rw [hB]
  refine mk_int_le ht0 (fun u => Finset.sum_nonneg fun i _ => norm_nonneg _) hint (fun u hu => ?_)
  rw [mk_cur D H hH hc hu.1.le hu.2 htf]
  calc ∑ i ∈ H.cur D u, ‖Work.acc D.ζ D.ε (H.cur D u) (D.γ u) i‖
      ≤ ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j :=
        Finset.sum_le_sum fun i hi => mk_acc_le D.ζ D.ε (H.cur D u) (D.γ u) hi
    _ = _ := mk_cur_sum_eq D H u

/-- The occupation bound on a prefix: the labels outside the fixed set have bounded occupation. -/
lemma mk_outside (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {n : ℕ} {t : ℝ} (hc : H.Current D n t) (htf : t ≤ D.tf) {C : ℝ}
    (hocc : ∀ u ∈ Icc 0 D.tf, ∀ x : Pos,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ ≤ C * logScale N ^ 4)
    {i : Fin N} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ t) :
    ∫ u in t₁..t₂, ∑ l ∈ Finset.univ.filter (fun l => l ∉ H.before D n),
      ((1 + ‖(D.γ u i).1 - (D.γ u l).1‖ / D.ε) ^ 3)⁻¹ ≤ C * logScale N ^ 4 * (t₂ - t₁) := by
  have hε := block_eps_pos D hN
  have hnn : ∀ u, 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => l ∉ H.before D n),
      ((1 + ‖(D.γ u i).1 - (D.γ u l).1‖ / D.ε) ^ 3)⁻¹ := fun u =>
    Finset.sum_nonneg fun l _ => inv_nonneg.2 (pow_nonneg (by
      have := div_nonneg (norm_nonneg ((D.γ u i).1 - (D.γ u l).1)) hε.le; linarith) 3)
  have hconst : IntervalIntegrable (fun _ : ℝ => C * logScale N ^ 4) volume t₁ t₂ :=
    intervalIntegrable_const
  have key := mk_int_le h12 hnn hconst (fun u hu => ?_)
  · rw [intervalIntegral.integral_const, smul_eq_mul] at key
    linarith [key]
  · have hut : u < t := lt_of_lt_of_le hu.2 ht₂
    have hu0 : 0 ≤ u := le_of_lt (lt_of_le_of_lt ht₁ hu.1)
    have hsub : Finset.univ.filter (fun l => l ∉ H.before D n) ⊆
        Finset.univ.filter (fun j => j ∉ H.cur D u) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact fun hcl => hl (mk_cur_sub D H hH hc hut hcl)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => ?_)).trans
      (hocc u ⟨hu0, hut.le.trans htf⟩ (D.γ u i).1)
    exact inv_nonneg.2 (pow_nonneg (by
      have := div_nonneg (norm_nonneg ((D.γ u i).1 - (D.γ u l).1)) hε.le; linarith) 3)

/-- The box bound on `[0,t]`: velocities and positions stay below `N³` when the acceleration is small. -/
lemma mk_box (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hN3 : (3 : ℝ) ≤ N)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2)
    {t : ℝ} (ht0 : 0 ≤ t) (htf : t ≤ D.tf) (ht1 : t ≤ 1) (hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2) :
    ∀ i, ∀ s ∈ Icc 0 t, ‖D.γ s i‖ ≤ (N : ℝ) ^ 3 := by
  intro i s hs
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 D.tf := Icc_subset_Icc_right htf
  have hsys := mk_sys_univ D hD htf
  have hε := block_eps_pos D hN
  have hcf := hD.cut
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun v => (D.γ v i).2)
      (charge N • ∑ j ∈ Finset.univ.erase i, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)) (Icc 0 t) u := by
    intro u hu
    have h := hsys.velocity i (Finset.mem_univ _) u hu
    simpa using h
  have hacc : ∀ v ∈ Icc 0 t, ‖charge N • ∑ j ∈ Finset.univ.erase i, coreForce D.ζ D.ε ((D.γ v i).1 - (D.γ v j).1)‖
      ≤ 8 / D.ε ^ 2 := fun v _ => mk_force_bound D.ζ hcf hε (by omega) (D.γ v) i
  have hv : ∀ u ∈ Icc 0 t, ‖(D.γ u i).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro u hu
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hacc (convex_Icc 0 t)
      (left_mem_Icc.2 ht0) hu
    have hu' : ‖u - 0‖ ≤ t := by rw [sub_zero, Real.norm_of_nonneg hu.1]; exact hu.2
    have h1 : ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ 8 / D.ε ^ 2 * t := by
      have hb' : ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ 8 / D.ε ^ 2 * ‖u - 0‖ := hb
      exact hb'.trans (mul_le_mul_of_nonneg_left hu' (by positivity))
    have h2 : ‖(D.γ 0 i).2‖ ≤ (N : ℝ) ^ 2 := (norm_snd_le _).trans (hbox i)
    have h3 := norm_le_insert' ((D.γ u i).2) ((D.γ 0 i).2)
    linarith
  have hp : ∀ u ∈ Icc 0 t, ‖(D.γ u i).1‖ ≤ 3 * (N : ℝ) ^ 2 := by
    intro u hu
    have hpd : ∀ v ∈ Icc 0 t, HasDerivWithinAt (fun w => (D.γ w i).1) (D.γ v i).2 (Icc 0 t) v := by
      intro v hv
      exact hsys.position i (Finset.mem_univ _) v hv
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hpd hv (convex_Icc 0 t)
      (left_mem_Icc.2 ht0) hu
    have hu' : ‖u - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg hu.1]; linarith [hu.2]
    have hb' : ‖(D.γ u i).1 - (D.γ 0 i).1‖ ≤ 2 * (N : ℝ) ^ 2 * ‖u - 0‖ := hb
    have h1 : ‖(D.γ u i).1 - (D.γ 0 i).1‖ ≤ 2 * (N : ℝ) ^ 2 :=
      hb'.trans (by nlinarith [hu', sq_nonneg (N : ℝ)])
    have h2 : ‖(D.γ 0 i).1‖ ≤ (N : ℝ) ^ 2 := (norm_fst_le _).trans (hbox i)
    have h3 := norm_le_insert' ((D.γ u i).1) ((D.γ 0 i).1)
    linarith
  have hs2 := hv s hs
  have hs1 := hp s hs
  rw [Prod.norm_def]
  refine max_le (hs1.trans ?_) (hs2.trans ?_)
  · nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.2 hN3)]
  · nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.2 hN3)]

/-! ### Exponent arithmetic -/

lemma mk_rpow_mul_eq {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

/-- `2 x^a x^b / x^{-c} = 2 x^{a+b+c}`. -/
lemma mk_rhs_eq {x : ℝ} (hx : 0 < x) (a b c : ℝ) : 2 * x ^ a * x ^ b / x ^ (-c) = 2 * x ^ (a + b + c) := by
  rw [Real.rpow_neg hx.le, div_inv_eq_mul, Real.rpow_add hx (a + b) c, Real.rpow_add hx a b]
  ring

/-- `x^a (x⁻¹ / x^{-b} / (x^e)²) = x^{a-1+b-2e}`. -/
lemma mk_small_eq {x : ℝ} (hx : 0 < x) (a b e : ℝ) :
    x ^ a * (x⁻¹ / x ^ (-b) / (x ^ e) ^ 2) = x ^ (a - 1 + b - 2 * e) := by
  have h2 : (x ^ e) ^ 2 = x ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  have h1 : x⁻¹ = x ^ (-1 : ℝ) := (Real.rpow_neg_one x).symm
  have e1 : x ^ (a - 1 + b - 2 * e) = x ^ a * x ^ (-1 : ℝ) * x ^ b * (x ^ (2 * e))⁻¹ := by
    rw [show a - 1 + b - 2 * e = (a + (-1 : ℝ) + b) + (-(2 * e)) by ring, Real.rpow_add hx,
      Real.rpow_add hx, Real.rpow_add hx, Real.rpow_neg hx.le (2 * e)]
  rw [e1, h2, h1, Real.rpow_neg hx.le b, div_inv_eq_mul]
  ring

/-- The powers of `N` used for the data, uniformly for `β ∈ [7/10, 739/1000]` and `N` large. -/
lemma mk_numeric (CR : ℝ) (hCR : 1 ≤ CR) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N → ∀ β : ℝ, 7 / 10 ≤ β → β ≤ 739 / 1000 →
    CR * (likelihoodScale N * (charge N / coreRadius β N / sc eW N ^ 2)) ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) ∧
    CR * likelihoodScale N ≤ 2 * sc eH N * sc eW N / coreRadius β N ∧
    2 * sc eH N * sc eW N / coreRadius β N ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
    8 / coreRadius β N ^ 2 * (2 * sc eH N) ≤ (N : ℝ) ^ 2 ∧
    2 * sc eH N ≤ 1 ∧ sc eH N ≤ sc eW N := by
  obtain ⟨A1, hA1⟩ := mk_absorb CR (1 / 10000) (by norm_num)
  obtain ⟨A2, hA2⟩ := mk_absorb CR (1 / 5) (by norm_num)
  obtain ⟨A3, hA3⟩ := mk_absorb 2 (3 / 200) (by norm_num)
  obtain ⟨A4, hA4⟩ := mk_absorb 16 (69 / 100) (by norm_num)
  obtain ⟨A5, hA5⟩ := mk_absorb 2 (-eH) (by unfold eH eta; norm_num)
  refine ⟨max (max (max (max A1 A2) (max A3 A4)) A5) 3, fun N hN hN3 β hβ1 hβ2 => ?_⟩
  have hA1' := hA1 N (by omega)
  have hA2' := hA2 N (by omega)
  have hA3' := hA3 N (by omega)
  have hA4' := hA4 N (by omega)
  have hA5' := hA5 N (by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  have hch : ∀ n : ℕ, charge n = (n : ℝ)⁻¹ := fun _ => rfl
  have hsc : ∀ e : ℝ, sc e N = (N : ℝ) ^ e := fun _ => rfl
  have hpep : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := rfl
  have hε : ∀ β : ℝ, coreRadius β N = (N : ℝ) ^ (-β) := fun _ => rfl
  have hEH : eH ≤ eW := by unfold eH eW eta; norm_num
  simp only [hch, hsc, hpep, hε]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- small field
    rw [mk_small_eq hx]
    have hE : (100315 * eta - 1 + β - 2 * eW) + 1 / 100000 ≤ -(1 / 10000) := by
      unfold eW eta; norm_num; linarith
    have hsplit : (N : ℝ) ^ (100315 * eta - 1 + β - 2 * eW) =
        (N : ℝ) ^ (-(1 / 100000 : ℝ)) * (N : ℝ) ^ ((100315 * eta - 1 + β - 2 * eW) + 1 / 100000) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hmono := mk_rpow_le hx1 hE
    rw [hsplit]
    calc CR * ((N : ℝ) ^ (-(1 / 100000 : ℝ)) * (N : ℝ) ^ ((100315 * eta - 1 + β - 2 * eW) + 1 / 100000))
        = (CR * (N : ℝ) ^ ((100315 * eta - 1 + β - 2 * eW) + 1 / 100000)) * (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by ring
      _ ≤ ((N : ℝ) ^ (1 / 10000 : ℝ) * (N : ℝ) ^ (-(1 / 10000 : ℝ))) * (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hA1' hmono (Real.rpow_nonneg hx.le _)
            (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg hx.le _)
      _ = (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
          rw [mk_rpow_mul_eq hx]; norm_num
  · -- k ≤ Th, the first part
    have hA : (N : ℝ) ^ (100315 * eta) * (N : ℝ) ^ (1 / 5 : ℝ) = (N : ℝ) ^ (100315 * eta + 1 / 5) :=
      mk_rpow_mul_eq hx _ _
    calc CR * (N : ℝ) ^ (100315 * eta)
        ≤ (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (100315 * eta) :=
          mul_le_mul_of_nonneg_right hA2' (Real.rpow_nonneg hx.le _)
      _ = (N : ℝ) ^ (100315 * eta + 1 / 5) := by rw [mul_comm]; exact mk_rpow_mul_eq hx _ _
      _ ≤ (N : ℝ) ^ (eH + eW + β) := mk_rpow_le hx1 (by unfold eH eW eta; norm_num; linarith)
      _ ≤ 2 * (N : ℝ) ^ (eH + eW + β) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) one_le_two
      _ = 2 * (N : ℝ) ^ eH * (N : ℝ) ^ eW / (N : ℝ) ^ (-β) := (mk_rhs_eq hx eH eW β).symm
  · -- Th ≤ N^(1/2)
    rw [mk_rhs_eq hx]
    calc 2 * (N : ℝ) ^ (eH + eW + β)
        ≤ (N : ℝ) ^ (3 / 200 : ℝ) * (N : ℝ) ^ (eH + eW + β) :=
          mul_le_mul_of_nonneg_right hA3' (Real.rpow_nonneg hx.le _)
      _ = (N : ℝ) ^ (3 / 200 + (eH + eW + β)) := mk_rpow_mul_eq hx _ _
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := mk_rpow_le hx1 (by unfold eH eW eta; norm_num; linarith)
  · -- the box bound
    have hsq : ((N : ℝ) ^ (-β)) ^ 2 = (N : ℝ) ^ (-(2 * β)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    rw [hsq, Real.rpow_neg hx.le, div_inv_eq_mul]
    calc 8 * (N : ℝ) ^ (2 * β) * (2 * (N : ℝ) ^ eH)
        = 16 * ((N : ℝ) ^ (2 * β) * (N : ℝ) ^ eH) := by ring
      _ ≤ (N : ℝ) ^ (69 / 100 : ℝ) * ((N : ℝ) ^ (2 * β) * (N : ℝ) ^ eH) :=
          mul_le_mul_of_nonneg_right hA4' (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
      _ = (N : ℝ) ^ (69 / 100 : ℝ) * ((N : ℝ) ^ (2 * β + eH)) := by rw [mk_rpow_mul_eq hx]
      _ = (N : ℝ) ^ (69 / 100 + (2 * β + eH)) := by rw [mk_rpow_mul_eq hx]
      _ ≤ (N : ℝ) ^ (2 : ℝ) := mk_rpow_le hx1 (by unfold eH eta; norm_num; linarith)
      _ = (N : ℝ) ^ 2 := Real.rpow_two _
  · -- 2 N^eH ≤ 1
    calc 2 * (N : ℝ) ^ eH ≤ (N : ℝ) ^ (-eH) * (N : ℝ) ^ eH :=
          mul_le_mul_of_nonneg_right hA5' (Real.rpow_nonneg hx.le _)
      _ = (N : ℝ) ^ (-eH + eH) := mk_rpow_mul_eq hx _ _
      _ = 1 := by simp
  · exact mk_rpow_le hx1 hEH

/-- The integrals of the pair forces leaving the current set and the fixed set are bounded by `2 C k W`. -/
lemma mk_ext_bounds (D : Block N) (H : Entries N) {n : ℕ} {t : ℝ} (hcur : H.Current D n t) (ht0 : 0 ≤ t) :
    0 ≤ H.extB D t ∧ 0 ≤ H.extU D n t := by
  refine ⟨intervalIntegral.integral_nonneg ht0 (fun u _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j),
    intervalIntegral.integral_nonneg ht0 (fun u _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j)⟩

/-- **The data of the work estimates on a prefix** (`Work.Data` for `⟨W, ε, k, 2Hs W/ε, 0⟩`, `Δ = 10⁻⁵`, `Dd = 3`, `C₀ = 2C`). -/
theorem mk_data (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K)
    (hCR : 1 ≤ CR) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        Work.Data ζ ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ (1 / 100000) C₀ 3 (H.before D n) (H.entry D) D.γ t := by
  obtain ⟨C, c, hC, -, m, N₁, hR⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨N₂, hNum⟩ := mk_numeric CR hCR
  refine ⟨2 * C, by linarith, max (max N₁ N₂) 3, fun f N hN hN2 D hζD hR' H hH n t hP => ?_⟩
  rw [← hζD]
  have hN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ 3).trans hN)
  have hN₂' : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ 3).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ 3).trans hN
  have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hx1 : (1 : ℝ) ≤ N := by linarith
  have hx : (0 : ℝ) < N := by linarith
  have hRB := hR f hR'.data N hN₁ hN2 D hR'.physical hR'.m₀_eq hR'.k_low hR'.k_up hR'.ref hR'.force H hH
  obtain ⟨hcur, hcard, hY⟩ := hP
  obtain ⟨hβ1, hβ2⟩ := hR'.physical.beta
  obtain ⟨hN1, hN2n, hN3n, hN4, hN5, hN6⟩ := hNum N hN₂' hN3 D.β hβ1 hβ2
  have hD := hR'.physical
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hεdef : D.ε = coreRadius D.β N := rfl
  have hεpos : 0 < D.ε := block_eps_pos D (by omega)
  have hWpos : 0 < sc eW N := Real.rpow_pos_of_pos hx _
  have hWne : sc eW N ≠ 0 := hWpos.ne'
  have hεne : D.ε ≠ 0 := hεpos.ne'
  have hk1 : (1 : ℝ) ≤ D.k := by
    refine le_trans ?_ hR'.k_low
    unfold likelihoodScale
    exact Real.one_le_rpow hx1 (by unfold eta; norm_num)
  have hsc : ∀ e : ℝ, sc e N = (N : ℝ) ^ e := fun _ => rfl
  have hHsW : sc eH N ≤ sc eW N := hN6
  have hkpos : 0 ≤ D.k := by linarith
  have hεle : D.ε ≤ 1 := by
    rw [hεdef]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hβ1])
  have hεlo : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ D.ε := by
    rw [hεdef, coreRadius]
    exact mk_rpow_le hx1 (by push_cast; linarith [hβ2])
  have hWlo : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ sc eW N := by
    rw [hsc]
    exact mk_rpow_le hx1 (by push_cast; unfold eW eta; norm_num)
  have hWup : sc eW N ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) := by
    rw [hsc]
    exact mk_rpow_le hx1 (by push_cast; unfold eW eta; norm_num)
  have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
    have h1 : t ≤ 2 * sc eH N := htf.trans hD.range.2
    have h2 : 8 / D.ε ^ 2 * t ≤ 8 / D.ε ^ 2 * (2 * sc eH N) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := hN4
    rw [← hεdef] at h3
    exact h2.trans h3
  have ht1 : t ≤ 1 := by
    have h1 : t ≤ 2 * sc eH N := htf.trans hD.range.2
    linarith
  obtain ⟨hbd1, hbd2⟩ := mk_ext_bounds D H hcur ht0
  have hYk : H.Y D t ≤ D.k * sc eW N := hY.trans (mul_le_mul_of_nonneg_left hHsW hkpos)
  have hsumB : C * (D.k * sc eH N + H.Y D t) ≤ 2 * C * D.k * sc eW N := by
    have h1 : D.k * sc eH N + H.Y D t ≤ 2 * (D.k * sc eW N) := by
      linarith [mul_le_mul_of_nonneg_left hHsW hkpos]
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : C * (2 * (D.k * sc eW N)) = 2 * C * D.k * sc eW N := by ring
    linarith [h2, h3]
  have hRe := hRB.exterior n t hcur hcard
  have hbdU : H.extU D n t ≤ 2 * C * D.k * sc eW N := by linarith
  have hbdB : H.extB D t ≤ 2 * C * D.k * sc eW N := by linarith
  have hsmall : D.k * (charge N / D.ε / sc eW N ^ 2) ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    calc D.k * (charge N / D.ε / sc eW N ^ 2)
        ≤ (CR * likelihoodScale N) * (charge N / D.ε / sc eW N ^ 2) :=
          mul_le_mul_of_nonneg_right hR'.k_up (div_nonneg (div_nonneg (sv_charge_nonneg N) hεpos.le) (sq_nonneg _))
      _ = CR * (likelihoodScale N * (charge N / D.ε / sc eW N ^ 2)) := by ring
      _ ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) := hN1
  have ht_mul : t ≤ 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) := by
    have e : 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) = 2 * sc eH N := by
      field_simp
    rw [e]; exact htf.trans hD.range.2
  have hkTh : D.k ≤ 2 * sc eH N * sc eW N / D.ε := hR'.k_up.trans hN2n
  have hTh : 2 * sc eH N * sc eW N / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hN3n
  have hbox := mk_box D hD hN2 hx3 hR'.box ht0 htf ht1 hM
  refine ⟨⟨hWpos, hεpos, hk1, le_refl _⟩, ⟨hWlo, hWup, hεlo, hεle⟩, hcard, hsmall,
    ⟨ht0, ht_mul, hkTh, hTh⟩, mk_sys_univ D hD htf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s hs
    have h3 : (N : ℝ) ^ ((3 : ℕ) : ℝ) = (N : ℝ) ^ (3 : ℕ) := by rw [Real.rpow_natCast]
    rw [h3]
    exact hbox i s hs
  · exact (mk_ext_int D hD hN2 H n ht0 htf).trans hbdU
  · exact (mk_extB_int D hD hN2 H hH n hcur ht0 htf).trans hbdB
  · intro i _ t₁ ht₁ t₂ ht₂
    have hm := mk_outside (i := i) D hD hN2 H hH hcur htf hRB.occupation ht₁.1 ht₂.1 ht₂.2
    refine hm.trans ?_
    show C * logScale N ^ 4 * (t₂ - t₁) ≤ 2 * C * (logScale N ^ 4 * (t₂ - t₁) + 0 * (D.ε / sc eW N))
    have hX : 0 ≤ logScale N ^ 4 * (t₂ - t₁) := mul_nonneg (by positivity) (by linarith [ht₂.1])
    rw [zero_mul, add_zero]
    nlinarith [mul_nonneg hC.le hX]
  · show (0 : ℝ) * _ ≤ _
    rw [zero_mul]
    exact Real.rpow_nonneg hx.le _

end Proofs

end ChaosF

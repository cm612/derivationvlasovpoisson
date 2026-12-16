module

public import CoulombCutoff.Short.S3Product.OmitGreedy
public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential

/-!
# Lemma 4, step (2): the union bound

Realises step (2) of the proof of Lemma 4 (rev4 L436-448; node A.S3.10): for `l` disjoint groups
at prescribed levels `u_a`, with `k_a = k(u_a)`, the probability that such a configuration exists is at
most `N^{O(l)} ∏_a (e N π_a / k_a)^{k_a}`, `π_a := min(1, C log^C N /(N u_a))`.
The paper's reason: choose the centres and the groups, then condition on the centres; at most `l`
neighbours are themselves centres (cost `N^{O(l)}`); a neighbour `j` of `c` has `H(z_c, z_j) ≥ u`
with probability `≤ π` by Markov from `N sup_z ∫ H ≤ Λ`.
Lean form: `Λ` is the hypothesis constant (`N sup_z ∫ H(z,·) dμ ≤ Λ`, the paper's `C log^C N`),
`π_a = min 1 (Λ/(N u_a))`; `N^{O(l)}` is `N^{C₀ l}` with `C₀` an absolute constant (it does not
depend on `N, l, Λ ≥ 1`, `μ`, `H`), which is what the paper's argument gives. The event is
over the existence of centres and groups (`IsOmitConfig`).

Main declarations: `omit_union_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Fubini step: if each coordinate `j ∈ T` must lie in a set of mass `≤ p j` determined by the coordinate `r j ∉ T`, the product measure of the event is `≤ ∏ p j`. -/
theorem pi_event_le {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (H : α → α → ℝ) (hH : Measurable (Function.uncurry H))
    (T : Finset (Fin N)) (r : Fin N → Fin N) (hr : ∀ j ∈ T, r j ∉ T) (u p : Fin N → ℝ)
    (hp : ∀ j ∈ T, ∀ z, μ {z' | u j ≤ H z z'} ≤ ENNReal.ofReal (p j)) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ j ∈ T, u j ≤ H (Z (r j)) (Z j)} ≤
      ∏ j ∈ T, ENNReal.ofReal (p j) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ T)
  let B : Set ((∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α)) :=
    {q | ∀ j : {i // i ∈ T}, u j ≤ H (q.2 ⟨r j, hr j j.2⟩) (q.1 j)}
  have hB : MeasurableSet B := by
    have : B = ⋂ j : {i // i ∈ T}, {q | u j ≤ H (q.2 ⟨r j, hr j j.2⟩) (q.1 j)} := by
      ext q; simp [B]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    have h1 : Measurable fun q : (∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α) =>
        H (q.2 ⟨r j, hr j j.2⟩) (q.1 j) :=
      (hH.comp (((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_fst)) :
        Measurable fun q : (∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α) =>
          Function.uncurry H (q.2 ⟨r j, hr j j.2⟩, q.1 j))
    exact measurableSet_le measurable_const h1
  have hset : {Z : Fin N → α | ∀ j ∈ T, u j ≤ H (Z (r j)) (Z j)} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) (fun j => j ∈ T)) ⁻¹' B := by
    ext Z
    simp [B, MeasurableEquiv.piEquivPiSubtypeProd]
  rw [hset]
  have h2 := hmp.measure_preimage hB.nullMeasurableSet
  rw [h2]
  rw [Measure.prod_apply_symm hB]
  let : Fintype {i // i ∈ T} := Subtype.fintype _
  have key : ∀ y : (∀ i : {i // ¬ i ∈ T}, α),
      Measure.pi (fun _ : {i // i ∈ T} => μ) ((fun x => (x, y)) ⁻¹' B) ≤
        ∏ j ∈ T, ENNReal.ofReal (p j) := by
    intro y
    have : ((fun x => (x, y)) ⁻¹' B) =
        Set.pi Set.univ (fun j : {i // i ∈ T} => {z' | u j ≤ H (y ⟨r j, hr j j.2⟩) z'}) := by
      ext x; simp [B]
    rw [this, Measure.pi_pi]
    calc ∏ j : {i // i ∈ T}, μ {z' | u j ≤ H (y ⟨r j, hr j j.2⟩) z'}
        ≤ ∏ j : {i // i ∈ T}, ENNReal.ofReal (p j) :=
          Finset.prod_le_prod fun j _ => hp j j.2 _
      _ = ∏ j ∈ T, ENNReal.ofReal (p j) := (Finset.prod_subtype T (fun _ => Iff.rfl) fun j => ENNReal.ofReal (p j)).symm
  refine le_trans (b := ∫⁻ _y, ∏ j ∈ T, ENNReal.ofReal (p j) ∂(Measure.pi fun _ : {i // ¬ i ∈ T} => μ)) ?_ ?_
  · exact lintegral_mono key
  · rw [lintegral_const, measure_univ, mul_one]

/-- `binom(N, k) ≤ (eN/k)^k` for `k ≥ 1`. -/
theorem choose_le_exp_div (N k : ℕ) (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * N / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Nat.choose_le_pow_div (α := ℝ) k N
  have h2 := Real.pow_div_factorial_le_exp (k : ℝ) k.cast_nonneg k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h2
  have h3 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
    rw [← Real.exp_natCast_mul, mul_one]; exact h2
  calc (N.choose k : ℝ) ≤ (N : ℝ) ^ k / k.factorial := h1
    _ ≤ (Real.exp 1 * N / k) ^ k := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hf (pow_pos hk' k)]
      have : (0 : ℝ) ≤ (N : ℝ) ^ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 this]

/-- Numerical step: removing the `≤ l` centre labels from the groups costs at most `(2N)^l`. -/
theorem prod_pow_card_le {l N : ℕ} (hN : 1 ≤ N) (π : Fin l → ℝ) (hπ : ∀ a, 1 / (2 * (N : ℝ)) ≤ π a)
    (g : Fin l → Finset (Fin N)) (hdisj : ∀ a b, a ≠ b → Disjoint (g a) (g b))
    (S : Finset (Fin N)) (hS : S.card ≤ l) (k : Fin l → ℕ) (hcard : ∀ a, (g a).card = k a) :
    ∏ a, π a ^ (g a \ S).card ≤ (2 * (N : ℝ)) ^ l * ∏ a, π a ^ k a := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2N : (0 : ℝ) < 2 * N := by positivity
  have hπpos : ∀ a, 0 < π a := fun a => lt_of_lt_of_le (by positivity) (hπ a)
  have hone : ∀ a, 1 ≤ 2 * (N : ℝ) * π a := fun a => by
    have := hπ a
    rw [div_le_iff₀ h2N] at this; linarith
  have each : ∀ a, π a ^ (g a \ S).card ≤ (2 * (N : ℝ)) ^ (g a ∩ S).card * π a ^ k a := by
    intro a
    have hk : k a = (g a \ S).card + (g a ∩ S).card := by
      rw [← hcard a, Finset.card_sdiff_add_card_inter]
    have h1 : (1 : ℝ) ≤ (2 * (N : ℝ) * π a) ^ (g a ∩ S).card := one_le_pow₀ (hone a)
    have h0 : (0 : ℝ) ≤ π a ^ (g a \ S).card := (pow_pos (hπpos a) _).le
    calc π a ^ (g a \ S).card = π a ^ (g a \ S).card * 1 := (mul_one _).symm
      _ ≤ π a ^ (g a \ S).card * (2 * (N : ℝ) * π a) ^ (g a ∩ S).card :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = (2 * (N : ℝ)) ^ (g a ∩ S).card * π a ^ k a := by
          rw [hk, mul_pow, pow_add]; ring
  calc ∏ a, π a ^ (g a \ S).card
      ≤ ∏ a, ((2 * (N : ℝ)) ^ (g a ∩ S).card * π a ^ k a) :=
        Finset.prod_le_prod₀ (fun a _ => (pow_pos (hπpos a) ((g a \ S).card)).le) (fun a _ => each a)
    _ = (2 * (N : ℝ)) ^ (∑ a, (g a ∩ S).card) * ∏ a, π a ^ k a := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ (2 * (N : ℝ)) ^ l * ∏ a, π a ^ k a := by
        have hsum : ∑ a, (g a ∩ S).card ≤ l := by
          rw [← Finset.card_biUnion]
          · exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ => Finset.inter_subset_right)).trans hS
          · intro a _ b _ hab
            exact (hdisj a b hab).mono Finset.inter_subset_left Finset.inter_subset_left
        have : (1 : ℝ) ≤ 2 * N := by linarith
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ this hsum) ?_
        exact Finset.prod_nonneg fun a _ => (pow_pos (hπpos a) _).le

/-- The levels `u_m = 2^{1-m}` are positive. -/
theorem omitLevel_pos (m : ℕ) : 0 < omitLevel m := by
  unfold omitLevel; positivity

/-- The levels are at most `2`. -/
theorem omitLevel_le_two (m : ℕ) : omitLevel m ≤ 2 := by
  unfold omitLevel
  have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Markov: `μ{z' : u ≤ H z z'} ≤ min 1 (Λ / (N u))` when `N ∫ H z · dμ ≤ Λ`. -/
theorem omit_markov {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (H : α → α → ℝ) (hH : Measurable (Function.uncurry H))
    (hb : ∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) {N : ℕ} (hN : 0 < N) {Λ : ℝ}
    (hI : ∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) {u : ℝ} (hu : 0 < u) (z : α) :
    μ {z' | u ≤ H z z'} ≤ ENNReal.ofReal (min 1 (Λ / (N * u))) := by
  have hmeas : Measurable (H z) := hH.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (H z) μ :=
    Integrable.mono' (integrable_const (2 : ℝ)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb z x).1]; exact (hb z x).2)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => (hb z x).1) hint u
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : μ.real {z' | u ≤ H z z'} ≤ Λ / (N * u) := by
    rw [le_div_iff₀ (by positivity)]
    have := hI z
    nlinarith [hmk]
  have h2 : μ.real {z' | u ≤ H z z'} ≤ 1 := by
    have := measureReal_le_one (μ := μ) (s := {z' | u ≤ H z z'}); exact this
  rw [← ofReal_measureReal (μ := μ) (s := {z' | u ≤ H z z'})]
  exact ENNReal.ofReal_le_ofReal (le_min h2 h1)

/-- The probability that one fixed configuration of centres `c` and groups `g` occurs is at most
`(2N)^l ∏_a π_a^{k_a}` (A.S3.10, after conditioning on the centres). -/
theorem omit_config_le {N : ℕ} (hN : 2 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) (hH : Measurable (Function.uncurry H))
    (hb : ∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hI : ∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) (D₀ : ℝ) (l : ℕ) (m : Fin l → ℕ)
    (c : Fin l → Fin N) (g : Fin l → Finset (Fin N))
    (hdisj : ∀ a b, a ≠ b → Disjoint (g a) (g b))
    (hcard : ∀ a, (g a).card = omitGroupSize D₀ (omitLevel (m a))) :
    Measure.pi (fun _ : Fin N => μ) {Z | IsOmitConfig H D₀ Z l c m g} ≤
      ENNReal.ofReal ((2 * (N : ℝ)) ^ l *
        ∏ a, (min 1 (Λ / (N * omitLevel (m a)))) ^ omitGroupSize D₀ (omitLevel (m a))) := by
  classical
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set π : Fin l → ℝ := fun a => min 1 (Λ / (N * omitLevel (m a))) with hπdef
  set S : Finset (Fin N) := Finset.univ.image c with hSdef
  set T : Finset (Fin N) := Finset.univ.biUnion (fun a => g a \ S) with hTdef
  -- the data attached to a member `j` of a group
  let r : Fin N → Fin N := fun j => if h : ∃ a, j ∈ g a then c h.choose else j
  let u : Fin N → ℝ := fun j => if h : ∃ a, j ∈ g a then omitLevel (m h.choose) else 0
  let p : Fin N → ℝ := fun j => if h : ∃ a, j ∈ g a then π h.choose else 0
  have hchoose : ∀ a, ∀ j ∈ g a, ∀ h : ∃ b, j ∈ g b, h.choose = a := by
    intro a j hj h
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) h.choose_spec hj
  have hrj : ∀ a, ∀ j ∈ g a, r j = c a := by
    intro a j hj
    have h : ∃ b, j ∈ g b := ⟨a, hj⟩
    simp only [r, h, dite_true, hchoose a j hj h]
  have huj : ∀ a, ∀ j ∈ g a, u j = omitLevel (m a) := by
    intro a j hj
    have h : ∃ b, j ∈ g b := ⟨a, hj⟩
    simp only [u, h, dite_true, hchoose a j hj h]
  have hpj : ∀ a, ∀ j ∈ g a, p j = π a := by
    intro a j hj
    have h : ∃ b, j ∈ g b := ⟨a, hj⟩
    simp only [p, h, dite_true, hchoose a j hj h]
  have hmemT : ∀ j ∈ T, ∃ a, j ∈ g a ∧ j ∉ S := by
    intro j hj
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hj
    exact ⟨a, (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
  have hsub : {Z : Config N | IsOmitConfig H D₀ Z l c m g} ⊆
      {Z | ∀ j ∈ T, u j ≤ H (Z (r j)) (Z j)} := by
    intro Z hZ j hj
    obtain ⟨a, haj, -⟩ := hmemT j hj
    rw [hrj a j haj, huj a j haj]
    exact (hZ.2.2.2 a j haj).2
  have hr : ∀ j ∈ T, r j ∉ T := by
    intro j hj
    obtain ⟨a, haj, -⟩ := hmemT j hj
    rw [hrj a j haj]
    intro hcT
    obtain ⟨b, -, hb'⟩ := hmemT _ hcT
    exact hb' (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  have hp : ∀ j ∈ T, ∀ z, μ {z' | u j ≤ H z z'} ≤ ENNReal.ofReal (p j) := by
    intro j hj z
    obtain ⟨a, haj, -⟩ := hmemT j hj
    rw [huj a j haj, hpj a j haj]
    exact omit_markov μ H hH hb hNpos hI (omitLevel_pos _) z
  have h1 := (measure_mono hsub).trans (pi_event_le μ H hH T r hr u p hp)
  refine h1.trans ?_
  have hπnn : ∀ a, 0 ≤ π a := fun a =>
    le_min zero_le_one (div_nonneg (by linarith) (by have := omitLevel_pos (m a); positivity))
  have hpnn : ∀ j ∈ T, 0 ≤ p j := by
    intro j hj
    obtain ⟨a, haj, -⟩ := hmemT j hj
    rw [hpj a j haj]; exact hπnn a
  rw [← ENNReal.ofReal_prod_of_nonneg hpnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod : ∏ j ∈ T, p j = ∏ a, π a ^ (g a \ S).card := by
    rw [hTdef, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [Finset.prod_congr rfl (fun j hj => hpj a j (Finset.mem_sdiff.mp hj).1),
        Finset.prod_const]
    · intro a _ b _ hab
      exact (hdisj a b hab).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [hprod]
  refine prod_pow_card_le (by omega) π ?_ g hdisj S ?_ _ hcard
  · intro a
    refine le_min ?_ ?_
    · have : (1 : ℝ) ≤ 2 * N := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
        linarith
      rw [div_le_one (by positivity)]; exact this
    · have hu := omitLevel_pos (m a)
      have hu2 := omitLevel_le_two (m a)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · exact (Finset.card_image_le).trans (by simp)

/-- **Lemma 4, step (2) (A.S3.10; Q8).** There is an absolute `C₀` such that for all `N ≥ 2`,
probability `μ`, symmetric-or-not measurable `H : Phase → Phase → ℝ` with `0 ≤ H ≤ 2` and
`N ∫ H(z, ·) dμ ≤ Λ` for all `z` (`Λ ≥ 1`), every `D₀ > 0`, `l` and levels `m : Fin l → ℕ`,
the probability that `l` disjoint groups at levels `m` exist is at most
`N^{C₀ l} ∏_a (e N π_a / k_a)^{k_a}`. -/
theorem omit_union_bound :
    ∃ C₀ : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (μ : Measure Phase), IsProbabilityMeasure μ →
      ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) → ∀ D₀ : ℝ, 0 < D₀ →
      ∀ (l : ℕ) (m : Fin l → ℕ), (∀ a, m a < omitLevelCount N) →
        Measure.pi (fun _ : Fin N => μ)
          {Z | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
              IsOmitConfig H D₀ Z l c m g} ≤
          ENNReal.ofReal ((N : ℝ) ^ (C₀ * l) *
            ∏ a, (Real.exp 1 * N * min 1 (Λ / (N * omitLevel (m a))) /
              omitGroupSize D₀ (omitLevel (m a))) ^ omitGroupSize D₀ (omitLevel (m a))) := by
  refine ⟨3, ?_⟩
  intro N hN μ hμ H hH hb Λ hΛ hI D₀ hD₀ l m hm
  classical
  have hNpos : 0 < N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  set k : Fin l → ℕ := fun a => omitGroupSize D₀ (omitLevel (m a)) with hkdef
  set π : Fin l → ℝ := fun a => min 1 (Λ / (N * omitLevel (m a))) with hπdef
  have hk1 : ∀ a, 1 ≤ k a := by
    intro a
    have hu := omitLevel_pos (m a)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hπnn : ∀ a, 0 ≤ π a := fun a =>
    le_min zero_le_one (div_nonneg (by linarith) (by have := omitLevel_pos (m a); positivity))
  set G : Finset (Fin l → Finset (Fin N)) :=
    Fintype.piFinset (fun a => Finset.powersetCard (k a) (Finset.univ : Finset (Fin N))) with hG
  have hsub : {Z : Config N | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
        IsOmitConfig H D₀ Z l c m g} ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin l → Fin N)), ⋃ g ∈ G,
        {Z : Config N | IsOmitConfig H D₀ Z l c m g} := by
    rintro Z ⟨c, g, hZ⟩
    simp only [Set.mem_iUnion]
    refine ⟨c, Finset.mem_univ _, g, ?_, hZ⟩
    rw [hG, Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hZ.2.2.1 a⟩
  have hper : ∀ c : Fin l → Fin N, ∀ g ∈ G,
      Measure.pi (fun _ : Fin N => μ) {Z : Config N | IsOmitConfig H D₀ Z l c m g} ≤
        ENNReal.ofReal ((2 * (N : ℝ)) ^ l * ∏ a, π a ^ k a) := by
    intro c g _
    by_cases hex : ∃ Z : Config N, IsOmitConfig H D₀ Z l c m g
    · obtain ⟨Z0, hZ0⟩ := hex
      exact omit_config_le hN μ H hH hb hΛ hI D₀ l m c g hZ0.2.1 hZ0.2.2.1
    · have : {Z : Config N | IsOmitConfig H D₀ Z l c m g} = ∅ := by
        ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hZ => hex ⟨Z, hZ⟩
      rw [this, measure_empty]; exact zero_le
  have hcardG : G.card = ∏ a, N.choose (k a) := by
    rw [hG, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun a _ => by rw [Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  set B : ℝ := (2 * (N : ℝ)) ^ l * ∏ a, π a ^ k a with hB
  have hBnn : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ => pow_nonneg (hπnn a) _)
  have hunion : Measure.pi (fun _ : Fin N => μ)
      {Z : Config N | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
        IsOmitConfig H D₀ Z l c m g} ≤
      ENNReal.ofReal ((N : ℝ) ^ l * ((∏ a, (N.choose (k a) : ℝ)) * B)) := by
    refine (measure_mono hsub).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h2 : ∀ c : Fin l → Fin N,
        Measure.pi (fun _ : Fin N => μ)
          (⋃ g ∈ G, {Z : Config N | IsOmitConfig H D₀ Z l c m g}) ≤
        ENNReal.ofReal ((∏ a, (N.choose (k a) : ℝ)) * B) := by
      intro c
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun g hg => hper c g hg).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcardG, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      push_cast; rfl
    refine (Finset.sum_le_sum fun c _ => h2 c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    push_cast; rfl
  refine hunion.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : (N : ℝ) ^ ((3 : ℝ) * l) = (N : ℝ) ^ (3 * l) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [hexp]
  have hch : ∏ a, (N.choose (k a) : ℝ) ≤ ∏ a, (Real.exp 1 * N / k a) ^ k a :=
    Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _) fun a _ => choose_le_exp_div N (k a) (hk1 a)
  have h2N : (2 * (N : ℝ)) ^ l ≤ ((N : ℝ) ^ 2) ^ l := by
    refine pow_le_pow_left₀ (by positivity) ?_ l
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hprodπ : 0 ≤ ∏ a, π a ^ k a := Finset.prod_nonneg fun a _ => pow_nonneg (hπnn a) _
  have hfin : ∏ a, (Real.exp 1 * N * π a / k a) ^ k a =
      (∏ a, (Real.exp 1 * N / k a) ^ k a) * ∏ a, π a ^ k a := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_pow]; congr 1; ring
  have hN3 : (N : ℝ) ^ (3 * l) = (N : ℝ) ^ l * ((N : ℝ) ^ 2) ^ l := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hmain : ∏ a, (Real.exp 1 * N * min 1 (Λ / (N * omitLevel (m a))) /
        omitGroupSize D₀ (omitLevel (m a))) ^ omitGroupSize D₀ (omitLevel (m a)) =
      ∏ a, (Real.exp 1 * N * π a / k a) ^ k a := rfl
  rw [hmain, hfin, hN3, hB]
  have hP : 0 ≤ ∏ a, (N.choose (k a) : ℝ) := Finset.prod_nonneg fun a _ => Nat.cast_nonneg _
  have hNl : (0 : ℝ) ≤ (N : ℝ) ^ l := by positivity
  calc (N : ℝ) ^ l * ((∏ a, (N.choose (k a) : ℝ)) * ((2 * (N : ℝ)) ^ l * ∏ a, π a ^ k a))
      = (N : ℝ) ^ l * ((2 * (N : ℝ)) ^ l * ((∏ a, (N.choose (k a) : ℝ)) * ∏ a, π a ^ k a)) := by ring
    _ ≤ (N : ℝ) ^ l * (((N : ℝ) ^ 2) ^ l *
          ((∏ a, (Real.exp 1 * N / k a) ^ k a) * ∏ a, π a ^ k a)) := by
        refine mul_le_mul_of_nonneg_left ?_ hNl
        refine mul_le_mul h2N (mul_le_mul_of_nonneg_right hch hprodπ) (by positivity) (by positivity)
    _ = (N : ℝ) ^ l * ((N : ℝ) ^ 2) ^ l *
          ((∏ a, (Real.exp 1 * N / k a) ^ k a) * ∏ a, π a ^ k a) := by ring

end CoulombCutoff

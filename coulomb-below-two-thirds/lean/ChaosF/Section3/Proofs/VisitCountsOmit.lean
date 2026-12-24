module

public import ChaosF.Level1.Proofs.CatalogueFamilyFinal

/-! # Omission of labels for a finite family of sets (abstract counting for `visit_counts`)

Let `μ` be a probability measure on `α` and let the labels `Z : Fin N → α` be independent with law `μ`
(`Measure.pi`). Let `S σ` (`σ : ι`, `ι` finite) be sets with `μ (S σ) ≤ q σ`, and batch sizes `b σ ≥ 1`
with `e² N q σ ≤ b σ` and `∑ σ, e^{-b σ/2} ≤ 1`.

A *batch family* is a finite set `F` of pairs `⟨σ, A⟩` with `A ⊆ Fin N` of size `b σ`, whose label sets are
pairwise disjoint.  The bad event is that some batch family, all of whose labels `j ∈ A` satisfy `Z j ∈ S σ`,
has total size at least `T₀`.  Its probability is at most `e^{1 - T₀/2}`.  Off the bad event, a batch family of
maximal total size gives an omitted set `O` with `|O| < T₀`, and for every `σ` fewer than `b σ` labels outside
`O` lie in `S σ` (otherwise the family could be enlarged). -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

variable {α : Type*} [MeasurableSpace α]

/-- A batch: an index `σ` together with a set of labels. -/
abbrev VcBatch (ι : Type*) (N : ℕ) := Σ _ : ι, Finset (Fin N)

/-- The batches of size `b σ`. -/
noncomputable def vc_X {ι : Type*} [Fintype ι] (N : ℕ) (b : ι → ℕ) : Finset (VcBatch ι N) :=
  univ.sigma fun σ => powersetCard (b σ) univ

lemma vc_mem_X {ι : Type*} [Fintype ι] {N : ℕ} (b : ι → ℕ) (x : VcBatch ι N) :
    x ∈ vc_X N b ↔ x.2.card = b x.1 := by
  simp [vc_X, mem_sigma, Finset.mem_powersetCard]

/-- Pairwise disjoint label sets. -/
def vc_Adm {ι : Type*} {N : ℕ} (F : Finset (VcBatch ι N)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint x.2 y.2

/-- All labels of all batches are hit. -/
def vc_Hit {ι : Type*} {N : ℕ} (S : ι → Set α) (F : Finset (VcBatch ι N)) (Z : Fin N → α) : Prop :=
  ∀ x ∈ F, ∀ j ∈ x.2, Z j ∈ S x.1

/-- The sets that contain the label `j` through the batches of `F`. -/
def vc_R {ι : Type*} {N : ℕ} (S : ι → Set α) (F : Finset (VcBatch ι N)) (j : Fin N) : Set α :=
  {z | ∀ x ∈ F, j ∈ x.2 → z ∈ S x.1}

/-- Total batch size. -/
def vc_tot {ι : Type*} {N : ℕ} (b : ι → ℕ) (F : Finset (VcBatch ι N)) : ℕ :=
  ∑ x ∈ F, b x.1

/-- Weight of a batch: `q^b e^{b/2}`. -/
noncomputable def vc_wt {ι : Type*} {N : ℕ} (q : ι → ℝ) (b : ι → ℕ) (x : VcBatch ι N) : ℝ :=
  q x.1 ^ b x.1 * Real.exp (b x.1 / 2)

/-- Product of the weights of a batch family. -/
noncomputable def vc_pf {ι : Type*} {N : ℕ} (q : ι → ℝ) (b : ι → ℕ) (F : Finset (VcBatch ι N)) : ℝ :=
  ∏ x ∈ F, vc_wt q b x

lemma vc_pairwise_of_adm {ι : Type*} {N : ℕ} {F : Finset (VcBatch ι N)} (h : vc_Adm F) :
    (F : Set (VcBatch ι N)).PairwiseDisjoint fun x => x.2 :=
  fun x hx y hy hxy => h x hx y hy hxy

lemma vc_R_eq_univ {ι : Type*} {N : ℕ} (S : ι → Set α) (F : Finset (VcBatch ι N)) (j : Fin N)
    (hj : ∀ x ∈ F, j ∉ x.2) : vc_R S F j = univ := by
  ext z
  simp only [vc_R, mem_setOf_eq, mem_univ, iff_true]
  intro x hx hjx
  exact absurd hjx (hj x hx)

lemma vc_R_sub {ι : Type*} {N : ℕ} (S : ι → Set α) (F : Finset (VcBatch ι N)) (j : Fin N)
    {x : VcBatch ι N} (hx : x ∈ F) (hjx : j ∈ x.2) : vc_R S F j ⊆ S x.1 :=
  fun _ hz => hz x hx hjx

lemma vc_measure_pi_R {ι : Type*} {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (S : ι → Set α) (F : Finset (VcBatch ι N)) :
    (Measure.pi fun _ : Fin N => μ) (univ.pi fun j => toMeasurable μ (vc_R S F j)) =
      ∏ j, μ (vc_R S F j) := by
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ => measure_toMeasurable _

lemma vc_prod_R_le {ι : Type*} [Fintype ι] {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (S : ι → Set α) (q : ι → ℝ) (b : ι → ℕ) (hq : ∀ σ, 0 ≤ q σ)
    (hmass : ∀ σ, μ (S σ) ≤ ENNReal.ofReal (q σ))
    (F : Finset (VcBatch ι N)) (hF : vc_Adm F) (hcard : ∀ x ∈ F, x.2.card = b x.1) :
    ∏ j, μ (vc_R S F j) ≤ ENNReal.ofReal (∏ x ∈ F, q x.1 ^ b x.1) := by
  have h1 : ∏ j, μ (vc_R S F j) = ∏ j ∈ F.biUnion (fun x => x.2), μ (vc_R S F j) := by
    symm
    apply Finset.prod_subset (subset_univ _)
    intro j _ hj
    have hj' : ∀ x ∈ F, j ∉ x.2 := fun x hx hjx => hj (mem_biUnion.2 ⟨x, hx, hjx⟩)
    rw [vc_R_eq_univ S F j hj', measure_univ]
  have h2 : ∏ j ∈ F.biUnion (fun x => x.2), μ (vc_R S F j) =
      ∏ x ∈ F, ∏ j ∈ x.2, μ (vc_R S F j) :=
    Finset.prod_biUnion (vc_pairwise_of_adm hF)
  have h3 : ∏ x ∈ F, ∏ j ∈ x.2, μ (vc_R S F j) ≤ ∏ x ∈ F, ∏ j ∈ x.2, ENNReal.ofReal (q x.1) := by
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun x hx => ?_
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun j hj => ?_
    exact (measure_mono (vc_R_sub S F j hx hj)).trans (hmass x.1)
  have h4 : ∏ x ∈ F, ∏ j ∈ x.2, ENNReal.ofReal (q x.1) =
      ENNReal.ofReal (∏ x ∈ F, q x.1 ^ b x.1) := by
    have h5 : ∀ x ∈ F, ∏ j ∈ x.2, ENNReal.ofReal (q x.1) = ENNReal.ofReal (q x.1 ^ b x.1) := by
      intro x hx
      rw [Finset.prod_const, ← hcard x hx, ENNReal.ofReal_pow (hq x.1)]
    rw [Finset.prod_congr rfl h5, ENNReal.ofReal_prod_of_nonneg (fun x _ => pow_nonneg (hq x.1) _)]
  rw [h1, h2]
  exact h3.trans h4.le

lemma vc_pi_meas_le {ι : Type*} [Fintype ι] {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (S : ι → Set α) (q : ι → ℝ) (b : ι → ℕ) (hq : ∀ σ, 0 ≤ q σ)
    (hmass : ∀ σ, μ (S σ) ≤ ENNReal.ofReal (q σ))
    (F : Finset (VcBatch ι N)) (hF : vc_Adm F) (hcard : ∀ x ∈ F, x.2.card = b x.1) :
    (Measure.pi fun _ : Fin N => μ) (univ.pi fun j => toMeasurable μ (vc_R S F j)) ≤
      ENNReal.ofReal (∏ x ∈ F, q x.1 ^ b x.1) := by
  rw [vc_measure_pi_R μ S F]
  exact vc_prod_R_le μ S q b hq hmass F hF hcard

lemma vc_pf_nonneg {ι : Type*} {N : ℕ} (q : ι → ℝ) (b : ι → ℕ) (hq : ∀ σ, 0 ≤ q σ)
    (F : Finset (VcBatch ι N)) : 0 ≤ vc_pf q b F :=
  Finset.prod_nonneg fun x _ => mul_nonneg (pow_nonneg (hq x.1) _) (Real.exp_pos _).le

lemma vc_pf_ge {ι : Type*} {N : ℕ} (q : ι → ℝ) (b : ι → ℕ) (T₀ : ℝ) (F : Finset (VcBatch ι N))
    (hT : T₀ ≤ (vc_tot b F : ℝ)) (hq : ∀ σ, 0 ≤ q σ) :
    ∏ x ∈ F, q x.1 ^ b x.1 ≤ Real.exp (-T₀ / 2) * vc_pf q b F := by
  have hpf : ∀ x ∈ F, q x.1 ^ b x.1 = vc_wt q b x * Real.exp (-(b x.1 : ℝ) / 2) := by
    intro x _
    unfold vc_wt
    rw [mul_assoc, ← Real.exp_add, show (b x.1 : ℝ) / 2 + -(b x.1 : ℝ) / 2 = 0 by ring,
      Real.exp_zero, mul_one]
  have hsum : ∑ x ∈ F, (-(b x.1 : ℝ) / 2) = -((vc_tot b F : ℕ) : ℝ) / 2 := by
    unfold vc_tot
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Nat.cast_sum]
  have hexp : ∏ x ∈ F, Real.exp (-(b x.1 : ℝ) / 2) = Real.exp (-((vc_tot b F : ℕ) : ℝ) / 2) := by
    rw [← Real.exp_sum, hsum]
  have hle : Real.exp (-((vc_tot b F : ℕ) : ℝ) / 2) ≤ Real.exp (-T₀ / 2) :=
    Real.exp_le_exp.2 (by linarith)
  calc ∏ x ∈ F, q x.1 ^ b x.1 = ∏ x ∈ F, (vc_wt q b x * Real.exp (-(b x.1 : ℝ) / 2)) :=
        Finset.prod_congr rfl hpf
    _ = vc_pf q b F * Real.exp (-((vc_tot b F : ℕ) : ℝ) / 2) := by
        rw [Finset.prod_mul_distrib, hexp]; rfl
    _ ≤ vc_pf q b F * Real.exp (-T₀ / 2) :=
        mul_le_mul_of_nonneg_left hle (vc_pf_nonneg q b hq F)
    _ = Real.exp (-T₀ / 2) * vc_pf q b F := mul_comm _ _

lemma vc_pf_term {N : ℕ} (q : ℝ) (hq : 0 ≤ q) (b : ℕ) (hb : 1 ≤ b)
    (hbq : Real.exp 2 * ((N : ℝ) * q) ≤ b) :
    ((N.choose b : ℕ) : ℝ) * (q ^ b * Real.exp (b / 2)) ≤ Real.exp (-(b : ℝ) / 2) := by
  have h1 : ((N.choose b : ℕ) : ℝ) ≤ (N : ℝ) ^ b / (b.factorial : ℝ) := by
    have := Nat.choose_le_pow_div (α := ℝ) b N
    simpa using this
  have h2 : ((N : ℝ) * q) ^ b / (b.factorial : ℝ) ≤ Real.exp (-(b : ℝ)) :=
    pow_div_factorial_le_exp_neg (by positivity) hb hbq
  have hq' : 0 ≤ q ^ b := pow_nonneg hq b
  have h3 : ((N.choose b : ℕ) : ℝ) * q ^ b ≤ ((N : ℝ) * q) ^ b / (b.factorial : ℝ) := by
    rw [mul_pow]
    calc ((N.choose b : ℕ) : ℝ) * q ^ b ≤ (N : ℝ) ^ b / (b.factorial : ℝ) * q ^ b :=
          mul_le_mul_of_nonneg_right h1 hq'
      _ = (N : ℝ) ^ b * q ^ b / (b.factorial : ℝ) := by ring
  have h4 : ((N.choose b : ℕ) : ℝ) * (q ^ b * Real.exp (b / 2)) =
      (((N.choose b : ℕ) : ℝ) * q ^ b) * Real.exp (b / 2) := by ring
  rw [h4]
  calc (((N.choose b : ℕ) : ℝ) * q ^ b) * Real.exp (b / 2)
      ≤ ((N : ℝ) * q) ^ b / (b.factorial : ℝ) * Real.exp (b / 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ ≤ Real.exp (-(b : ℝ)) * Real.exp (b / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(b : ℝ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring

lemma vc_sum_X {ι : Type*} [Fintype ι] {N : ℕ} (q : ι → ℝ) (b : ι → ℕ) :
    ∑ x ∈ vc_X N b, vc_wt q b x =
      ∑ σ, ((N.choose (b σ) : ℕ) : ℝ) * (q σ ^ b σ * Real.exp (b σ / 2)) := by
  unfold vc_X
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hA : ∀ A ∈ powersetCard (b σ) (univ : Finset (Fin N)),
      vc_wt q b ⟨σ, A⟩ = q σ ^ b σ * Real.exp (b σ / 2) := fun A _ => rfl
  rw [Finset.sum_congr rfl hA, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma vc_pf_sum_le {ι : Type*} [Fintype ι] {N : ℕ} (q : ι → ℝ) (b : ι → ℕ) (hq : ∀ σ, 0 ≤ q σ)
    (hb1 : ∀ σ, 1 ≤ b σ) (hbq : ∀ σ, Real.exp 2 * ((N : ℝ) * q σ) ≤ b σ)
    (hsum : ∑ σ, Real.exp (-(b σ : ℝ) / 2) ≤ 1) :
    ∑ F ∈ (vc_X N b).powerset, vc_pf q b F ≤ Real.exp 1 := by
  have hwn : ∀ x : VcBatch ι N, 0 ≤ vc_wt q b x := fun x =>
    mul_nonneg (pow_nonneg (hq x.1) _) (Real.exp_pos _).le
  have hw : ∑ x ∈ vc_X N b, vc_wt q b x ≤ 1 := by
    rw [vc_sum_X]
    exact le_trans (Finset.sum_le_sum fun σ _ => vc_pf_term (N := N) (q σ) (hq σ) (b σ) (hb1 σ) (hbq σ)) hsum
  calc ∑ F ∈ (vc_X N b).powerset, vc_pf q b F
      = ∑ F ∈ (vc_X N b).powerset, ∏ x ∈ F, vc_wt q b x := rfl
    _ = ∏ x ∈ vc_X N b, (1 + vc_wt q b x) := (Finset.prod_one_add _).symm
    _ ≤ ∏ x ∈ vc_X N b, Real.exp (vc_wt q b x) :=
        Finset.prod_le_prod₀ (fun x _ => by linarith [hwn x])
          (fun x _ => by linarith [Real.add_one_le_exp (vc_wt q b x)])
    _ = Real.exp (∑ x ∈ vc_X N b, vc_wt q b x) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hw

/-- **Abstract omission.**  With probability at least `1 - e^{1 - T₀/2}` the labels satisfy: there is a set `O`
of size below `T₀`, such that for every `σ` fewer than `b σ` labels outside `O` lie in `S σ`. -/
theorem vc_abstract_counts (N : ℕ) {ι : Type*} [Fintype ι] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : ι → Set α) (q : ι → ℝ) (b : ι → ℕ) (T₀ : ℝ)
    (hq : ∀ σ, 0 ≤ q σ) (hmass : ∀ σ, μ (S σ) ≤ ENNReal.ofReal (q σ))
    (hb1 : ∀ σ, 1 ≤ b σ) (hbq : ∀ σ, Real.exp 2 * ((N : ℝ) * q σ) ≤ b σ)
    (hsum : ∑ σ, Real.exp (-(b σ : ℝ) / 2) ≤ 1) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (1 - T₀ / 2)) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) < T₀ ∧
        ∀ σ, ((univ.filter fun j => j ∉ O ∧ Z j ∈ S σ).card : ℝ) < b σ := by
  classical
  set Ff : Finset (Finset (VcBatch ι N)) :=
    (vc_X N b).powerset.filter fun F => vc_Adm F ∧ T₀ ≤ (vc_tot b F : ℝ) with hFf
  set P : Finset (VcBatch ι N) → Set (Fin N → α) :=
    fun F => univ.pi fun j => toMeasurable μ (vc_R S F j) with hP
  set B : Set (Fin N → α) := ⋃ F ∈ Ff, P F with hB
  have hBm : MeasurableSet B :=
    Finset.measurableSet_biUnion _ fun F _ => MeasurableSet.univ_pi fun j => measurableSet_toMeasurable _ _
  refine ⟨Bᶜ, hBm.compl, ?_, ?_⟩
  · rw [compl_compl]
    calc (Measure.pi fun _ : Fin N => μ) B ≤ ∑ F ∈ Ff, (Measure.pi fun _ : Fin N => μ) (P F) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ F ∈ Ff, ENNReal.ofReal (Real.exp (-T₀ / 2) * vc_pf q b F) := by
          refine Finset.sum_le_sum fun F hF => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hF
          obtain ⟨hFX, hadm, hT⟩ := hF
          have hcard : ∀ x ∈ F, x.2.card = b x.1 := fun x hx =>
            (vc_mem_X b x).1 (hFX hx)
          refine (vc_pi_meas_le μ S q b hq hmass F hadm hcard).trans (ENNReal.ofReal_le_ofReal ?_)
          exact vc_pf_ge q b T₀ F hT hq
      _ = ENNReal.ofReal (∑ F ∈ Ff, Real.exp (-T₀ / 2) * vc_pf q b F) :=
          (ENNReal.ofReal_sum_of_nonneg fun F _ =>
            mul_nonneg (Real.exp_pos _).le (vc_pf_nonneg q b hq F)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-T₀ / 2) * Real.exp 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun F _ _ => vc_pf_nonneg q b hq F)).trans
              (vc_pf_sum_le q b hq hb1 hbq hsum)) (Real.exp_pos _).le
      _ = ENNReal.ofReal (Real.exp (1 - T₀ / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
  · intro Z hZ
    have hZB : Z ∉ B := hZ
    set Good : Finset (Finset (VcBatch ι N)) :=
      (vc_X N b).powerset.filter fun F => vc_Adm F ∧ vc_Hit S F Z with hGood
    have hne : Good.Nonempty := ⟨∅, by
      rw [hGood, Finset.mem_filter]
      exact ⟨Finset.empty_mem_powerset _, by simp [vc_Adm], by simp [vc_Hit]⟩⟩
    obtain ⟨F₀, hF₀, hmax⟩ := Finset.exists_max_image Good (fun F => vc_tot b F) hne
    rw [hGood, Finset.mem_filter, Finset.mem_powerset] at hF₀
    obtain ⟨hF₀X, hF₀adm, hF₀hit⟩ := hF₀
    have hF₀card : ∀ x ∈ F₀, x.2.card = b x.1 := fun x hx => (vc_mem_X b x).1 (hF₀X hx)
    have hlt : (vc_tot b F₀ : ℝ) < T₀ := by
      by_contra hcon
      have hcon' : T₀ ≤ (vc_tot b F₀ : ℝ) := not_lt.1 hcon
      apply hZB
      refine Set.mem_iUnion₂.2 ⟨F₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hF₀X, hF₀adm, hcon'⟩, ?_⟩
      rw [Set.mem_univ_pi]
      intro j
      exact subset_toMeasurable _ _ (fun x hx hjx => hF₀hit x hx j hjx)
    have hcardO : ((F₀.biUnion fun x => x.2).card : ℝ) = (vc_tot b F₀ : ℝ) := by
      rw [Finset.card_biUnion (vc_pairwise_of_adm hF₀adm)]
      unfold vc_tot
      push_cast
      exact Finset.sum_congr rfl fun x hx => by rw [hF₀card x hx]
    refine ⟨F₀.biUnion fun x => x.2, by rw [hcardO]; exact hlt, ?_⟩
    intro σ
    by_contra hcon
    have hcon' : (b σ : ℝ) ≤ ((univ.filter fun j => j ∉ (F₀.biUnion fun x => x.2) ∧ Z j ∈ S σ).card : ℝ) :=
      not_lt.1 hcon
    have hle : b σ ≤ (univ.filter fun j => j ∉ (F₀.biUnion fun x => x.2) ∧ Z j ∈ S σ).card := by
      exact_mod_cast hcon'
    obtain ⟨A, hAL, hAcard⟩ := Finset.exists_subset_card_eq hle
    have hAO : ∀ j ∈ A, j ∉ (F₀.biUnion fun x => x.2) ∧ Z j ∈ S σ := by
      intro j hj
      have := hAL hj
      rw [Finset.mem_filter] at this
      exact this.2
    set x : VcBatch ι N := ⟨σ, A⟩ with hx
    have hxX : x ∈ vc_X N b := (vc_mem_X b x).2 hAcard
    have hxnot : x ∉ F₀ := by
      intro hx0
      have hne' : A.Nonempty := by
        rw [← Finset.card_pos, hAcard]; exact hb1 σ
      obtain ⟨j, hj⟩ := hne'
      exact (hAO j hj).1 (mem_biUnion.2 ⟨x, hx0, hj⟩)
    have hmem : insert x F₀ ∈ Good := by
      rw [hGood, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨insert_subset hxX hF₀X, ?_, ?_⟩
      · intro y hy z hz hyz
        rcases mem_insert.1 hy with hy1 | hy1 <;> rcases mem_insert.1 hz with hz1 | hz1
        · exact absurd (hy1.trans hz1.symm) hyz
        · subst hy1
          exact Finset.disjoint_left.2 fun j hjA hjz => (hAO j hjA).1 (mem_biUnion.2 ⟨z, hz1, hjz⟩)
        · subst hz1
          exact Finset.disjoint_left.2 fun j hjy hjA => (hAO j hjA).1 (mem_biUnion.2 ⟨y, hy1, hjy⟩)
        · exact hF₀adm y hy1 z hz1 hyz
      · intro y hy j hj
        rcases mem_insert.1 hy with hy1 | hy1
        · subst hy1
          exact (hAO j hj).2
        · exact hF₀hit y hy1 j hj
    have hsumins : vc_tot b (insert x F₀) = b σ + vc_tot b F₀ := by
      unfold vc_tot
      rw [Finset.sum_insert hxnot]
    have hmx := hmax (insert x F₀) hmem
    have : b σ + vc_tot b F₀ ≤ vc_tot b F₀ := by
      rw [← hsumins]; exact hmx
    have := hb1 σ
    omega

end ChaosF.Proofs

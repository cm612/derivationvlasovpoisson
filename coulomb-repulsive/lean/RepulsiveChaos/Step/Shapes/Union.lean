module
public import RepulsiveChaos.Step.Shapes.Factor
public import RepulsiveChaos.Step.Shapes.Moments

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

instance : Countable GridCell := by
  unfold GridCell
  infer_instance

/-- A sum over tuples of a product of coordinatewise sums factorises. -/
theorem tsum_pi_prod {X : Type*} (m : ℕ) (g : Fin m → X → ℝ≥0∞) :
    ∑' x : Fin m → X, ∏ l, g l (x l) = ∏ l, ∑' x, g l x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    simp only [ih]
    rw [ENNReal.tsum_mul_right]

/-- Off the grid, a closed-cube family covers a point at most once. -/
lemma sum_ind_le_one_of_offgrid {d : ℝ} (hd : 0 < d) {x : Pos}
    (hx : ∀ (k : Fin 3) (n : ℤ), x k ≠ d * n) (T : Finset GridCell) :
    ∑ c ∈ T, (closedCube d c).indicator (fun _ => (1:ℝ)) x ≤ 1 := by
  by_cases h : ∃ c ∈ T, x ∈ closedCube d c
  · obtain ⟨c0, hc0, hx0⟩ := h
    rw [Finset.sum_eq_single c0]
    · simp [hx0]
    · intro c _ hne
      rw [Set.indicator_of_notMem (fun hin => hne (cube_unique_offgrid hd hx hin hx0))]
    · intro h'
      exact absurd hc0 h'
  · push Not at h
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro c hc
      exact Set.indicator_of_notMem (fun hin => h c hc hin) _

/-- The one-particle law puts no mass on the grid hyperplanes. -/
lemma oneLaw_offgrid_ae (f : ℝ → Phase → ℝ) (t : ℝ) (d : ℝ) :
    ∀ᵐ z ∂(oneLaw f t), ∀ (k : Fin 3) (n : ℤ), z.1 k ≠ d * n := by
  rw [ae_iff]
  have hsub : {z : Phase | ¬ ∀ (k : Fin 3) (n : ℤ), z.1 k ≠ d * n} ⊆
      ⋃ (k : Fin 3), ⋃ (n : ℤ), {z : Phase | z.1 k = d * n} := by
    intro z hz
    simp only [Set.mem_setOf_eq, not_forall, not_not] at hz
    obtain ⟨k, n, h⟩ := hz
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨n, h⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun k => measure_iUnion_null fun n => ?_
  exact withDensity_absolutelyContinuous _ _ (phase_coord_hyperplane_null k _)

lemma sum_anchor_le_integral {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) (T : Finset GridCell) :
    ∑ c ∈ T, ∫ z, anchorW d c ψ z ∂(oneLaw f t) ≤ ∫ z, Real.exp (ψ z) ∂(oneLaw f t) := by
  have hm : Measurable (f t) := (density_continuous hf ht).measurable
  have hnn : ∀ z, 0 ≤ f t z := fun z => (hf.positive t ht z).le
  have hexp_int : Integrable (fun z => Real.exp (ψ z)) (oneLaw f t) :=
    oneLaw_integrable hm hnn ((weight_integrable hf ht hψm hψ).congr
      (ae_of_all _ fun z => mul_comm _ _))
  rw [← integral_finsetSum T fun c _ => oneLaw_integrable hm hnn (anchor_integrable hf ht hψm hψ d c)]
  refine integral_mono_ae (integrable_finsetSum T fun c _ =>
    oneLaw_integrable hm hnn (anchor_integrable hf ht hψm hψ d c)) hexp_int ?_
  filter_upwards [oneLaw_offgrid_ae f t d] with z hz
  have hsum : ∑ c ∈ T, anchorW d c ψ z =
      (∑ c ∈ T, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1) * Real.exp (ψ z) := by
    unfold anchorW
    rw [Finset.sum_mul]
  rw [hsum]
  have h1 := sum_ind_le_one_of_offgrid hd hz T
  calc (∑ c ∈ T, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1) * Real.exp (ψ z)
      ≤ 1 * Real.exp (ψ z) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (ψ z) := one_mul _

lemma tsum_anchor_le_integral {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) :
    ∑' c : GridCell, ENNReal.ofReal (∫ z, anchorW d c ψ z ∂(oneLaw f t)) ≤
      ENNReal.ofReal (∫ z, Real.exp (ψ z) ∂(oneLaw f t)) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun c _ => integral_nonneg fun z => anchorW_nonneg d c ψ z)]
  exact ENNReal.ofReal_le_ofReal (sum_anchor_le_integral hf ht hψm hψ hd T)

/-- Markov's inequality for an exponential event. -/
lemma markov_exp_event {N : ℕ} (μ : Measure (Fin N → Phase)) [IsFiniteMeasure μ]
    (P : (Fin N → Phase) → ℝ) (hnn : ∀ Z, 0 ≤ P Z) (hint : Integrable P μ) (θ : ℝ) :
    μ {Z | Real.exp θ ≤ P Z} ≤ ENNReal.ofReal (Real.exp (-θ) * ∫ Z, P Z ∂μ) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn) hint (Real.exp θ)
  have hreal : μ.real {Z | Real.exp θ ≤ P Z} ≤ Real.exp (-θ) * ∫ Z, P Z ∂μ := by
    calc μ.real {Z | Real.exp θ ≤ P Z}
        = Real.exp (-θ) * (Real.exp θ * μ.real {Z | Real.exp θ ≤ P Z}) := by
          rw [Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos θ).ne', one_mul]
      _ ≤ Real.exp (-θ) * ∫ Z, P Z ∂μ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  calc μ {Z | Real.exp θ ≤ P Z}
      = ENNReal.ofReal (μ.real {Z | Real.exp θ ≤ P Z}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- The anchored product is integrable for the product law. -/
lemma anchored_prod_integrable {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} {N m : ℕ} (i : Fin m → Fin N) (hi : Function.Injective i)
    (c : Fin m → GridCell) (U : Finset GridCell) :
    Integrable (fun Z : Fin N → Phase => ∏ j, particleW d i c U ψ j (Z j))
      (Measure.pi fun _ : Fin N => oneLaw f t) := by
  have := oneLaw_finite hf ht
  have hm : Measurable (f t) := (density_continuous hf ht).measurable
  have hnn : ∀ z, 0 ≤ f t z := fun z => (hf.positive t ht z).le
  refine Integrable.fintype_prod (fun j => ?_)
  by_cases hj : ∃ l, i l = j
  · obtain ⟨l, rfl⟩ := hj
    have heq : particleW d i c U ψ (i l) = anchorW d (c l) ψ :=
      funext (particleW_anchor d hi c U ψ l)
    rw [heq]
    exact oneLaw_integrable hm hnn (anchor_integrable hf ht hψm hψ d (c l))
  · have heq : particleW d i c U ψ j = hW d U ψ :=
      funext (particleW_nonanchor d i c U ψ j hj)
    rw [heq]
    exact oneLaw_integrable hm hnn (hW_integrable hf ht hψm hψ d U)

lemma mem_Ucube_iff (d : ℝ) (U : Finset GridCell) (x : Pos) :
    x ∈ Ucube d U ↔ inCubes d U x := by
  simp [Ucube, inCubes, mem_iUnion₂]

/-- Sum over the labels hit by an injective map. -/
lemma sum_hit {N m : ℕ} (i : Fin m → Fin N) (hi : Function.Injective i) (g : Fin N → ℝ) :
    ∑ j, (if ∃ l, i l = j then g j else 0) = ∑ l, g (i l) := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun j => ∃ l, i l = j)) = Finset.univ.image i := by
    ext j
    simp [eq_comm]
  rw [hfilt, Finset.sum_image (fun l _ l' _ h => hi h)]

/-- On an anchored configuration the product is the exponential of the weighted count. -/
lemma anchored_eq_exp_sum {N m : ℕ} (d : ℝ) (ψ : Phase → ℝ) (i : Fin m → Fin N)
    (hi : Function.Injective i) (c : Fin m → GridCell) (cells : Fin m → Finset GridCell)
    (hcc : ∀ l, c l ∈ cells l) (Z : Fin N → Phase)
    (hin : ∀ l, (Z (i l)).1 ∈ closedCube d (c l)) :
    (∏ l, anchorW d (c l) ψ (Z (i l))) *
        ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d (Finset.univ.biUnion cells) ψ (Z j)) =
      Real.exp (∑ j ∈ Finset.univ.filter
        (fun j => inCubes d (Finset.univ.biUnion cells) (Z j).1), ψ (Z j)) := by
  set U := Finset.univ.biUnion cells with hU
  have hanch : ∀ l, anchorW d (c l) ψ (Z (i l)) = Real.exp (ψ (Z (i l))) := by
    intro l
    unfold anchorW
    rw [Set.indicator_of_mem (hin l), one_mul]
  have hhit : ∀ l, inCubes d U (Z (i l)).1 := by
    intro l
    exact ⟨c l, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hcc l⟩, hin l⟩
  have hpart : ∀ j, (if ∃ l, i l = j then (1:ℝ) else hW d U ψ (Z j)) =
      Real.exp (if ∃ l, i l = j then 0 else (if inCubes d U (Z j).1 then ψ (Z j) else 0)) := by
    intro j
    by_cases h : ∃ l, i l = j
    · rw [if_pos h, if_pos h, Real.exp_zero]
    · rw [if_neg h, if_neg h]
      unfold hW
      congr 1
      simp [mem_Ucube_iff]
  rw [Finset.prod_congr rfl (fun l _ => hanch l), Finset.prod_congr rfl (fun j _ => hpart j)]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.sum_filter]
  have hG := sum_hit i hi (fun j => ψ (Z j))
  have hH : ∀ j, (if ∃ l, i l = j then ψ (Z j) else 0) +
      (if ∃ l, i l = j then 0 else (if inCubes d U (Z j).1 then ψ (Z j) else 0)) =
      (if inCubes d U (Z j).1 then ψ (Z j) else 0) := by
    intro j
    by_cases h : ∃ l, i l = j
    · obtain ⟨l, rfl⟩ := h
      rw [if_pos ⟨l, rfl⟩, if_pos ⟨l, rfl⟩, if_pos (hhit l)]
      ring
    · rw [if_neg h, if_neg h]
      ring
  calc ∑ l, ψ (Z (i l)) + ∑ j, (if ∃ l, i l = j then 0 else (if inCubes d U (Z j).1 then ψ (Z j) else 0))
      = ∑ j, (if ∃ l, i l = j then ψ (Z j) else 0) +
          ∑ j, (if ∃ l, i l = j then 0 else (if inCubes d U (Z j).1 then ψ (Z j) else 0)) := by
        rw [hG]
    _ = ∑ j, ((if ∃ l, i l = j then ψ (Z j) else 0) +
          (if ∃ l, i l = j then 0 else (if inCubes d U (Z j).1 then ψ (Z j) else 0))) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ j, (if inCubes d U (Z j).1 then ψ (Z j) else 0) := Finset.sum_congr rfl fun j _ => hH j

/-- Off the grid, anchors of a bad family can be chosen injectively. -/
lemma exists_anchors {N m : ℕ} {d : ℝ} (hd : 0 < d) (Z : Fin N → Phase)
    (hZ : ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n)
    (cells : Fin m → Finset GridCell) (hdisj : ∀ l l', l ≠ l' → Disjoint (cells l) (cells l'))
    (hocc : ∀ l, (occupiedLabels d (cells l) Z).Nonempty) :
    ∃ (i : Fin m → Fin N) (c : Fin m → GridCell), Function.Injective i ∧
      (∀ l, c l ∈ cells l) ∧ (∀ l, (Z (i l)).1 ∈ closedCube d (c l)) := by
  have hex : ∀ l, ∃ j : Fin N, inCubes d (cells l) (Z j).1 := by
    intro l
    obtain ⟨j, hj⟩ := hocc l
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  choose i hi using hex
  have hcell : ∀ l, ∃ c ∈ cells l, (Z (i l)).1 ∈ closedCube d c := fun l => hi l
  choose c hc hcin using hcell
  refine ⟨i, c, ?_, hc, hcin⟩
  intro l l' h
  by_contra hne
  have hcne : c l ≠ c l' := by
    intro heq
    exact Finset.disjoint_left.1 (hdisj l l' hne) (hc l) (heq ▸ hc l')
  obtain ⟨k, n, hk⟩ := grid_of_two_cubes hd (hcin l) (h ▸ hcin l') hcne
  exact hZ (i l) k n hk

/-- Nonnegativity of the anchored product. -/
lemma anchored_prod_nonneg {N m : ℕ} (d : ℝ) (ψ : Phase → ℝ) (i : Fin m → Fin N)
    (c : Fin m → GridCell) (U : Finset GridCell) (Z : Fin N → Phase) :
    0 ≤ (∏ l, anchorW d (c l) ψ (Z (i l))) *
      ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d U ψ (Z j)) := by
  refine mul_nonneg (Finset.prod_nonneg fun l _ => anchorW_nonneg _ _ _ _)
    (Finset.prod_nonneg fun j _ => ?_)
  by_cases h : ∃ l, i l = j
  · simp only [h, if_true]; exact zero_le_one
  · simp only [h, if_false]; exact hW_nonneg _ _ _ _

/-- The anchored event for one family has probability at most `exp(-θ) · ∏ I_l · exp(n)`. -/
lemma anchored_event_le {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) {N m : ℕ} (c₀ K : ℝ)
    (hK : K = Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖))
    (hKc : K * c₀ ^ 3 ≤ 1) (hNd : (N:ℝ) * d ^ 3 = c₀ ^ 3)
    (i : Fin m → Fin N) (hi : Function.Injective i)
    (c : Fin m → GridCell) (cells : Fin m → Finset GridCell) (θ : ℝ) :
    (Measure.pi fun _ : Fin N => oneLaw f t)
        {Z | Real.exp θ ≤ (∏ l, anchorW d (c l) ψ (Z (i l))) *
          ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d (Finset.univ.biUnion cells) ψ (Z j))} ≤
      ENNReal.ofReal (Real.exp (-θ) * ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
        Real.exp (∑ l, ((cells l).card : ℝ)))) := by
  have := oneLaw_finite hf ht
  set U := Finset.univ.biUnion cells with hU
  have hint : Integrable (fun Z : Fin N → Phase => (∏ l, anchorW d (c l) ψ (Z (i l))) *
      ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d U ψ (Z j)))
      (Measure.pi fun _ : Fin N => oneLaw f t) := by
    refine (anchored_prod_integrable (d := d) hf ht hψm hψ i hi c U).congr (ae_of_all _ fun Z => ?_)
    exact (integrand_eq_prod d i c U ψ Z).symm
  refine (markov_exp_event _ _ (fun Z => anchored_prod_nonneg d ψ i c U Z) hint θ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (anchored_integral_le hf ht hψm hψ hd i hi c U).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun l _ =>
    integral_nonneg fun z => anchorW_nonneg d (c l) ψ z)
  apply Real.exp_le_exp.2
  have hUcard : (U.card : ℝ) ≤ ∑ l, ((cells l).card : ℝ) := by
    have := Finset.card_biUnion_le (s := Finset.univ) (t := cells)
    have h2 : (U.card : ℝ) ≤ ((∑ l, (cells l).card : ℕ) : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_sum] using h2
  have hUnn : (0:ℝ) ≤ U.card := Nat.cast_nonneg _
  have hexp : (N:ℝ) * ((U.card:ℝ) * ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3))
      = (U.card:ℝ) * (K * c₀ ^ 3) := by
    rw [hK, ← hNd]; ring
  rw [hexp]
  have hU1 : (U.card:ℝ) * (K * c₀ ^ 3) ≤ (U.card:ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hKc hUnn
  linarith

/-- The exponent threshold for a family of cells. -/
noncomputable def thetaC (lamN lamM L Q : ℝ) {m : ℕ} (cells : Fin m → Finset GridCell) : ℝ :=
  lamN * (∑ l, ((cells l).card : ℝ)) + lamM * ((m:ℝ) * L + Q)

/-- Configurations with a bad family of occupied connected cell sets. -/
def chanBad (d : ℝ) (ψ : Phase → ℝ) (N : ℕ) (lamN lamM L Q : ℝ) : Set (Config N) :=
  {Z | ∃ (m : ℕ) (cells : Fin m → Finset GridCell),
    (∀ l, CubeConnected d (cells l) ∧ (occupiedLabels d (cells l) Z).Nonempty) ∧
    (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) ∧
    thetaC lamN lamM L Q cells <
      ∑ j ∈ Finset.univ.filter (fun j => inCubes d (Finset.univ.biUnion cells) (Z j).1), ψ (Z j)}

/-- The cell families of shape type `(c, k)`: the cells `cells l` are connected of size `k l + 1`
containing `c l`, taken from the shape families `F`. -/
noncomputable def Fl (d : ℝ) (F : GridCell → ℕ → Finset (Finset GridCell))
    {m : ℕ} (c : Fin m → GridCell) (k : Fin m → ℕ) (l : Fin m) : Finset (Finset GridCell) :=
  (F (c l) (k l + 1)).filter (fun S => c l ∈ S ∧ S.card = k l + 1)

/-- Cover: an off-grid bad configuration lies in an anchored event for some family. -/
lemma chanBad_cover {N : ℕ} {d : ℝ} (hd : 0 < d) (ψ : Phase → ℝ) (lamN lamM L Q : ℝ)
    (hQ : 0 ≤ Q) (hlamM : 0 ≤ lamM)
    (F : GridCell → ℕ → Finset (Finset GridCell))
    (hFmem : ∀ (c : GridCell) (n : ℕ) (S : Finset GridCell), CubeConnected d S → c ∈ S →
      S.card = n → S ∈ F c n)
    (Z : Config N) (hZ : ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n)
    (hbad : Z ∈ chanBad d ψ N lamN lamM L Q) :
    ∃ (m : ℕ) (i : Fin (m+1) → Fin N) (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ)
      (cells : Fin (m+1) → Finset GridCell),
      Function.Injective i ∧ (∀ l, cells l ∈ Fl d F c k l) ∧
      Real.exp (thetaC lamN lamM L Q cells) ≤
        (∏ l, anchorW d (c l) ψ (Z (i l))) *
          ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d (Finset.univ.biUnion cells) ψ (Z j)) := by
  obtain ⟨m, cells, hocc, hdisj, hlt⟩ := hbad
  rcases m with _ | m
  · exfalso
    have h0 : thetaC lamN lamM L Q cells = lamM * Q := by
      simp [thetaC]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j => inCubes d (Finset.univ.biUnion cells) (Z j).1),
        ψ (Z j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨c, hc, _⟩ := hj
      simp at hc
    rw [h0, hsum] at hlt
    have : 0 ≤ lamM * Q := mul_nonneg hlamM hQ
    linarith
  · have hne : ∀ l, (occupiedLabels d (cells l) Z).Nonempty := fun l => (hocc l).2
    obtain ⟨i, c, hinj, hc, hin⟩ := exists_anchors hd Z hZ cells hdisj hne
    refine ⟨m, i, c, fun l => (cells l).card - 1, cells, hinj, ?_, ?_⟩
    · intro l
      have hcard : (cells l).card - 1 + 1 = (cells l).card :=
        Nat.sub_add_cancel (Finset.card_pos.2 ⟨c l, hc l⟩)
      unfold Fl
      rw [Finset.mem_filter, hcard]
      exact ⟨hFmem (c l) (cells l).card (cells l) (hocc l).1 (hc l) rfl, hc l, rfl⟩
    · rw [anchored_eq_exp_sum d ψ i hinj c cells hc Z hin]
      exact Real.exp_le_exp.2 hlt.le

/-- Exponential form of `N · (2N)^{-λ} ≤ 2^{-λ}` for `λ ≥ 1`, `N ≥ 1`. -/
lemma N_exp_bound {N : ℕ} (hN : 1 ≤ N) {lamM : ℝ} (hlam : 1 ≤ lamM) :
    (N:ℝ) * Real.exp (-lamM * Real.log (2 * N)) ≤ Real.exp (-lamM * Real.log 2) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log (2 * N) = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hNpos.ne'
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [hlog]
  have h1 : (N:ℝ) * Real.exp (-lamM * Real.log N) ≤ 1 := by
    have heq : (N:ℝ) * Real.exp (-lamM * Real.log N) = Real.exp ((1 - lamM) * Real.log N) := by
      rw [show (1 - lamM) * Real.log N = Real.log N + -lamM * Real.log N by ring, Real.exp_add,
        Real.exp_log hNpos]
    rw [heq]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  calc (N:ℝ) * Real.exp (-lamM * (Real.log 2 + Real.log N))
      = ((N:ℝ) * Real.exp (-lamM * Real.log N)) * Real.exp (-lamM * Real.log 2) := by
        rw [mul_add, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-lamM * Real.log 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-lamM * Real.log 2) := one_mul _

/-- The shape-count series: `∑_k 27^{2(k+1)+1} e^{(1-λ)(k+1)} ≤ 1/3` when `729 e^{1-λ} ≤ 1/100`. -/
lemma sum_shape_series {lamN : ℝ} (h : 729 * Real.exp (1 - lamN) ≤ 1/100) :
    ∑' k : ℕ, ENNReal.ofReal ((27:ℝ)^(2*(k+1)+1) * Real.exp ((1 - lamN) * ((k:ℝ)+1))) ≤
      ENNReal.ofReal (1/3) := by
  have hterm : ∀ k : ℕ, (27:ℝ)^(2*(k+1)+1) * Real.exp ((1 - lamN) * ((k:ℝ)+1)) =
      27 * (729 * Real.exp (1 - lamN))^(k+1) := by
    intro k
    have e1 : (27:ℝ)^(2*(k+1)+1) = 27 * 729^(k+1) := by
      rw [show (729:ℝ) = 27^2 by norm_num, ← pow_mul]
      ring
    have e2 : Real.exp ((1 - lamN) * ((k:ℝ)+1)) = Real.exp (1 - lamN) ^ (k+1) := by
      rw [show (1 - lamN) * ((k:ℝ)+1) = ((k+1 : ℕ) : ℝ) * (1 - lamN) by push_cast; ring,
        Real.exp_natCast_mul]
    rw [e1, e2, mul_pow]
    ring
  have hgeom : ∀ k : ℕ, (27:ℝ) * (1/100)^(k+1) = (27/100) * (1/100)^k := fun k => by ring
  calc ∑' k : ℕ, ENNReal.ofReal ((27:ℝ)^(2*(k+1)+1) * Real.exp ((1 - lamN) * ((k:ℝ)+1)))
      = ∑' k : ℕ, ENNReal.ofReal (27 * (729 * Real.exp (1 - lamN))^(k+1)) :=
        tsum_congr fun k => by rw [hterm k]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (27 * (1/100)^(k+1)) :=
        tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_left₀ (by positivity) h _)
    _ = ENNReal.ofReal (∑' k : ℕ, (27 / 100) * (1/100:ℝ)^k) := by
        have hsumm : Summable (fun k : ℕ => (27:ℝ) * (1/100)^(k+1)) := by
          simp_rw [hgeom]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
        congr 1
        exact tsum_congr hgeom
    _ ≤ ENNReal.ofReal (1/3) := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

/-- Factorised sum over anchors and cell sizes. -/
lemma tsum_anchor_size_prod {X : Type*} (m : ℕ) (A : X → ℝ≥0∞) (B : ℕ → ℝ≥0∞) :
    ∑' (c : Fin m → X), ∑' (k : Fin m → ℕ), (∏ l, A (c l)) * (∏ l, B (k l)) =
      (∑' x, A x) ^ m * (∑' n, B n) ^ m := by
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, tsum_pi_prod m (fun _ => A), tsum_pi_prod m (fun _ => B)]
  simp [Finset.prod_const]

/-- The anchored event of one injective anchor pattern and one cell family. -/
def famEv {N m : ℕ} (d : ℝ) (ψ : Phase → ℝ) (lamN lamM L Q : ℝ) (i : Fin m → Fin N)
    (c : Fin m → GridCell) (cells : Fin m → Finset GridCell) : Set (Config N) :=
  {Z | Function.Injective i ∧ Real.exp (thetaC lamN lamM L Q cells) ≤
    (∏ l, anchorW d (c l) ψ (Z (i l))) *
      ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d (Finset.univ.biUnion cells) ψ (Z j))}

lemma famEv_measure_le {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) {N m : ℕ} (c₀ K : ℝ)
    (hK : K = Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖))
    (hKc : K * c₀ ^ 3 ≤ 1) (hNd : (N:ℝ) * d ^ 3 = c₀ ^ 3) (lamN lamM L Q : ℝ)
    (i : Fin m → Fin N) (c : Fin m → GridCell) (cells : Fin m → Finset GridCell) :
    (Measure.pi fun _ : Fin N => oneLaw f t) (famEv d ψ lamN lamM L Q i c cells) ≤
      ENNReal.ofReal (Real.exp (-(thetaC lamN lamM L Q cells)) *
        ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
          Real.exp (∑ l, ((cells l).card : ℝ)))) := by
  by_cases hi : Function.Injective i
  · refine (measure_mono ?_).trans (anchored_event_le hf ht hψm hψ hd c₀ K hK hKc hNd i hi c cells _)
    intro Z hZ
    exact hZ.2
  · have hempty : famEv d ψ lamN lamM L Q i c cells = ∅ := by
      ext Z
      simp [famEv, hi]
    rw [hempty, measure_empty]
    exact bot_le

/-- Algebraic identity: the product form of one cell-family bound. -/
lemma family_bound_alg (m : ℕ) (lamN lamM L Q : ℝ) (I : Fin m → ℝ) (k : Fin m → ℕ) :
    (∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) *
        (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) + lamM * ((m:ℝ) * L + Q))) *
          ((∏ l, I l) * Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ)))) =
      Real.exp (-(lamM * ((m:ℝ) * L + Q))) *
        ∏ l, ((27:ℝ) ^ (2 * (k l + 1) + 1) * Real.exp ((1 - lamN) * ((k l : ℝ) + 1)) * I l) := by
  have hS : ∑ l, (((k l + 1 : ℕ)) : ℝ) = ∑ l, ((k l : ℝ) + 1) := by
    push_cast; rfl
  have hexp1 : ∏ l, Real.exp ((1 - lamN) * ((k l : ℝ) + 1)) =
      Real.exp ((1 - lamN) * ∑ l, ((k l : ℝ) + 1)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  have hexp2 : Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) + lamM * ((m:ℝ) * L + Q))) *
      Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ)) =
      Real.exp (-(lamM * ((m:ℝ) * L + Q))) * Real.exp ((1 - lamN) * ∑ l, ((k l : ℝ) + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add, hS]
    congr 1
    ring
  calc (∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) *
        (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) + lamM * ((m:ℝ) * L + Q))) *
          ((∏ l, I l) * Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ))))
      = (∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) * (∏ l, I l) *
          (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) + lamM * ((m:ℝ) * L + Q))) *
            Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ))) := by ring
    _ = (∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) * (∏ l, I l) *
          (Real.exp (-(lamM * ((m:ℝ) * L + Q))) * Real.exp ((1 - lamN) * ∑ l, ((k l : ℝ) + 1))) := by
        rw [hexp2]
    _ = Real.exp (-(lamM * ((m:ℝ) * L + Q))) *
          ((∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) * (∏ l, Real.exp ((1 - lamN) * ((k l : ℝ) + 1))) *
            (∏ l, I l)) := by
        rw [hexp1]; ring
    _ = Real.exp (-(lamM * ((m:ℝ) * L + Q))) *
        ∏ l, ((27:ℝ) ^ (2 * (k l + 1) + 1) * Real.exp ((1 - lamN) * ((k l : ℝ) + 1)) * I l) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- The cell families of shape `(c, k)`, as a finite set. -/
noncomputable def famFinset (d : ℝ) (F : GridCell → ℕ → Finset (Finset GridCell))
    {m : ℕ} (c : Fin m → GridCell) (k : Fin m → ℕ) : Finset (Fin m → Finset GridCell) :=
  Fintype.piFinset (Fl d F c k)

lemma famFinset_card_le (d : ℝ) (F : GridCell → ℕ → Finset (Finset GridCell))
    (hFcard : ∀ (c : GridCell) (n : ℕ), (F c n).card ≤ 27 ^ (2 * n + 1))
    {m : ℕ} (c : Fin m → GridCell) (k : Fin m → ℕ) :
    ((famFinset d F c k).card : ℝ) ≤ ∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1) := by
  unfold famFinset
  rw [Fintype.card_piFinset]
  push_cast
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro l _
  have h1 : (Fl d F c k l).card ≤ 27 ^ (2 * (k l + 1) + 1) :=
    le_trans (Finset.card_filter_le _ _) (hFcard _ _)
  exact_mod_cast h1

/-- Union over the cell families of one shape `(c, k)` and one injective anchor pattern. -/
lemma fam_union_le {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) {N m : ℕ}
    (F : GridCell → ℕ → Finset (Finset GridCell))
    (hFcard : ∀ (c : GridCell) (n : ℕ), (F c n).card ≤ 27 ^ (2 * n + 1))
    (c₀ K : ℝ) (hK : K = Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖))
    (hKc : K * c₀ ^ 3 ≤ 1) (hNd : (N:ℝ) * d ^ 3 = c₀ ^ 3) (lamN lamM L Q : ℝ)
    (i : Fin (m+1) → Fin N) (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ) :
    (Measure.pi fun _ : Fin N => oneLaw f t)
        (⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM L Q i c cells) ≤
      ENNReal.ofReal ((∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) *
        (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) +
            lamM * (((m+1:ℕ):ℝ) * L + Q))) *
          ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
            Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ))))) := by
  have hnn : 0 ≤ ∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1) := by positivity
  have hterm : ∀ cells ∈ famFinset d F c k,
      (Measure.pi fun _ : Fin N => oneLaw f t) (famEv d ψ lamN lamM L Q i c cells) ≤
        ENNReal.ofReal (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) +
            lamM * (((m+1:ℕ):ℝ) * L + Q))) *
          ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
            Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ)))) := by
    intro cells hcells
    have hmem : ∀ l, cells l ∈ Fl d F c k l := by
      intro l
      exact (Fintype.mem_piFinset.1 hcells) l
    have hcard : ∀ l, (cells l).card = k l + 1 := fun l => (Finset.mem_filter.1 (hmem l)).2.2
    refine (famEv_measure_le hf ht hψm hψ hd c₀ K hK hKc hNd lamN lamM L Q i c cells).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [thetaC, hcard]
  calc (Measure.pi fun _ : Fin N => oneLaw f t)
        (⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM L Q i c cells)
      ≤ ∑ cells ∈ famFinset d F c k, (Measure.pi fun _ : Fin N => oneLaw f t)
          (famEv d ψ lamN lamM L Q i c cells) := measure_biUnion_finset_le _ _
    _ ≤ ∑ cells ∈ famFinset d F c k, ENNReal.ofReal (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) +
            lamM * (((m+1:ℕ):ℝ) * L + Q))) *
          ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
            Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ)))) := Finset.sum_le_sum hterm
    _ = ((famFinset d F c k).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) +
            lamM * (((m+1:ℕ):ℝ) * L + Q))) *
          ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
            Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (∏ l, (27:ℝ) ^ (2 * (k l + 1) + 1)) * ENNReal.ofReal (Real.exp (-(lamN * (∑ l, (((k l + 1 : ℕ)) : ℝ)) +
            lamM * (((m+1:ℕ):ℝ) * L + Q))) *
          ((∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
            Real.exp (∑ l, (((k l + 1 : ℕ)) : ℝ)))) := by
        gcongr ?_ * _
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (famFinset_card_le d F hFcard c k)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hnn]

/-- The real geometric bound for one level of the union. -/
lemma real_m_bound {N m : ℕ} (hN : 1 ≤ N) {lamM Q M : ℝ} (hlam : 1 ≤ lamM) (hQ : 0 ≤ Q)
    (hM0 : 0 ≤ M) (hM : 4 * M ≤ 3 * Real.exp (lamM * Real.log 2)) :
    (N:ℝ) ^ (m+1) * (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q))) * (M / 3) ^ (m+1)) ≤
      (1/4:ℝ) ^ (m+1) * Real.exp (-Q) := by
  have hNL := N_exp_bound hN hlam
  have hsplit : Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q))) =
      (Real.exp (-lamM * Real.log (2 * N))) ^ (m+1) * Real.exp (-lamM * Q) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hbase : (N:ℝ) * Real.exp (-lamM * Real.log (2 * N)) * (M / 3) ≤
      Real.exp (-lamM * Real.log 2) * (M / 3) :=
    mul_le_mul_of_nonneg_right hNL (by positivity)
  have hr : Real.exp (-lamM * Real.log 2) * (M / 3) ≤ 1 / 4 := by
    have hinv : Real.exp (-lamM * Real.log 2) * Real.exp (lamM * Real.log 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hM' : M / 3 ≤ Real.exp (lamM * Real.log 2) / 4 := by linarith
    calc Real.exp (-lamM * Real.log 2) * (M / 3)
        ≤ Real.exp (-lamM * Real.log 2) * (Real.exp (lamM * Real.log 2) / 4) :=
          mul_le_mul_of_nonneg_left hM' (Real.exp_pos _).le
      _ = 1 / 4 := by linear_combination hinv / 4
  have hexpQ : Real.exp (-lamM * Q) ≤ Real.exp (-Q) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hQ (sub_nonneg.2 hlam)])
  rw [hsplit]
  calc (N:ℝ) ^ (m+1) * ((Real.exp (-lamM * Real.log (2 * N))) ^ (m+1) * Real.exp (-lamM * Q) *
        (M / 3) ^ (m+1))
      = ((N:ℝ) * Real.exp (-lamM * Real.log (2 * N)) * (M / 3)) ^ (m+1) * Real.exp (-lamM * Q) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ (Real.exp (-lamM * Real.log 2) * (M / 3)) ^ (m+1) * Real.exp (-lamM * Q) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _)
          (Real.exp_pos _).le
    _ ≤ (1/4:ℝ) ^ (m+1) * Real.exp (-lamM * Q) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (Real.exp_pos _).le
    _ ≤ (1/4:ℝ) ^ (m+1) * Real.exp (-Q) :=
        mul_le_mul_of_nonneg_left hexpQ (by positivity)

/-- Constant-weighted version of the factorised tuple sum. -/
lemma tsum_mul_size {X : Type*} (m : ℕ) (A : X → ℝ≥0∞) (B : ℕ → ℝ≥0∞) (e : ℝ≥0∞) :
    ∑' c : Fin m → X, ∑' k : Fin m → ℕ, e * ∏ l, (A (c l) * B (k l)) =
      e * ((∑' x, A x) ^ m * (∑' n, B n) ^ m) := by
  have key : ∀ (c : Fin m → X) (k : Fin m → ℕ),
      e * ∏ l, (A (c l) * B (k l)) = e * ((∏ l, A (c l)) * (∏ l, B (k l))) := by
    intro c k
    rw [Finset.prod_mul_distrib]
  simp only [key]
  rw [← tsum_anchor_size_prod m A B]
  simp only [ENNReal.tsum_mul_left]

/-- Conversion of the ENNReal bound to a real bound. -/
lemma ennreal_conv (N k : ℕ) (e M : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M) :
    (N:ℝ≥0∞) ^ k * (ENNReal.ofReal e * (ENNReal.ofReal M ^ k * ENNReal.ofReal (1/3) ^ k)) =
      ENNReal.ofReal ((N:ℝ) ^ k * (e * (M / 3) ^ k)) := by
  have h3 : (M / 3) ^ k = M ^ k * (1/3) ^ k := by
    rw [div_eq_mul_one_div, mul_pow]
  have A1 : (0:ℝ) ≤ (N:ℝ) ^ k := pow_nonneg (Nat.cast_nonneg N) k
  rw [h3, ENNReal.ofReal_mul A1, ENNReal.ofReal_mul he, ENNReal.ofReal_mul (pow_nonneg hM k),
    ENNReal.ofReal_pow hM, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/3),
    ENNReal.ofReal_pow (Nat.cast_nonneg (α := ℝ) N), ENNReal.ofReal_natCast]

/-- The union over one level `m+1` of anchored families, summed over anchors and shapes. -/
lemma level_bound {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N)
    (F : GridCell → ℕ → Finset (Finset GridCell))
    (hFcard : ∀ (c : GridCell) (n : ℕ), (F c n).card ≤ 27 ^ (2 * n + 1))
    (c₀ K : ℝ) (hK : K = Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖))
    (hKc : K * c₀ ^ 3 ≤ 1) (hNd : (N:ℝ) * d ^ 3 = c₀ ^ 3) (lamN lamM Q : ℝ)
    (hlamN : 729 * Real.exp (1 - lamN) ≤ 1 / 100)
    (hM : 4 * (∫ z, Real.exp (ψ z) ∂(oneLaw f t)) ≤ 3 * Real.exp (lamM * Real.log 2))
    (m : ℕ) :
    ∑' (i : Fin (m+1) → Fin N), ∑' (c : Fin (m+1) → GridCell), ∑' (k : Fin (m+1) → ℕ),
      (Measure.pi fun _ : Fin N => oneLaw f t)
        (⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) ≤
    ENNReal.ofReal ((N:ℝ) ^ (m+1) * (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q))) *
      ((∫ z, Real.exp (ψ z) ∂(oneLaw f t)) / 3) ^ (m+1))) := by
  have hM0 : 0 ≤ ∫ z, Real.exp (ψ z) ∂(oneLaw f t) := integral_nonneg fun z => (Real.exp_pos _).le
  have hterm : ∀ (i : Fin (m+1) → Fin N) (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ),
      (Measure.pi fun _ : Fin N => oneLaw f t)
          (⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) ≤
        ENNReal.ofReal (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q)))) *
          ∏ l, (ENNReal.ofReal (∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
            ENNReal.ofReal ((27:ℝ) ^ (2 * (k l + 1) + 1) * Real.exp ((1 - lamN) * ((k l : ℝ) + 1)))) := by
    intro i c k
    refine (fam_union_le hf ht hψm hψ hd F hFcard c₀ K hK hKc hNd lamN lamM
      (Real.log (2 * N)) Q i c k).trans (le_of_eq ?_)
    rw [family_bound_alg (m+1) lamN lamM (Real.log (2 * N)) Q
      (fun l => ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) k]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => mul_nonneg (by positivity)
      (integral_nonneg fun z => anchorW_nonneg _ _ _ _))]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [mul_comm, ENNReal.ofReal_mul (integral_nonneg fun z => anchorW_nonneg _ _ _ _)]
  have hA := tsum_anchor_le_integral hf ht hψm hψ hd (L₀ := L₀) (d := d)
  have hB := sum_shape_series hlamN
  calc ∑' (i : Fin (m+1) → Fin N), ∑' (c : Fin (m+1) → GridCell), ∑' (k : Fin (m+1) → ℕ),
        (Measure.pi fun _ : Fin N => oneLaw f t)
          (⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells)
      ≤ ∑' (i : Fin (m+1) → Fin N), ∑' (c : Fin (m+1) → GridCell), ∑' (k : Fin (m+1) → ℕ),
          ENNReal.ofReal (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q)))) *
            ∏ l, (ENNReal.ofReal (∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
              ENNReal.ofReal ((27:ℝ) ^ (2 * (k l + 1) + 1) *
                Real.exp ((1 - lamN) * ((k l : ℝ) + 1)))) :=
        ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun c =>
          ENNReal.tsum_le_tsum fun k => hterm i c k
    _ = ∑' (i : Fin (m+1) → Fin N),
          ENNReal.ofReal (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q)))) *
            ((∑' x : GridCell, ENNReal.ofReal (∫ z, anchorW d x ψ z ∂(oneLaw f t))) ^ (m+1) *
              (∑' n : ℕ, ENNReal.ofReal ((27:ℝ) ^ (2 * (n + 1) + 1) *
                Real.exp ((1 - lamN) * ((n : ℝ) + 1)))) ^ (m+1)) := by
        refine tsum_congr fun i => ?_
        exact tsum_mul_size (m+1) (fun x => ENNReal.ofReal (∫ z, anchorW d x ψ z ∂(oneLaw f t)))
          (fun n : ℕ => ENNReal.ofReal ((27:ℝ) ^ (2 * (n + 1) + 1) *
            Real.exp ((1 - lamN) * ((n : ℝ) + 1))))
          (ENNReal.ofReal (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q)))))
    _ = (N:ℝ≥0∞) ^ (m+1) * (ENNReal.ofReal (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q)))) *
            ((∑' x : GridCell, ENNReal.ofReal (∫ z, anchorW d x ψ z ∂(oneLaw f t))) ^ (m+1) *
              (∑' n : ℕ, ENNReal.ofReal ((27:ℝ) ^ (2 * (n + 1) + 1) *
                Real.exp ((1 - lamN) * ((n : ℝ) + 1)))) ^ (m+1))) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ (N:ℝ≥0∞) ^ (m+1) * (ENNReal.ofReal (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q)))) *
            (ENNReal.ofReal (∫ z, Real.exp (ψ z) ∂(oneLaw f t)) ^ (m+1) *
              ENNReal.ofReal (1/3) ^ (m+1))) := by
        gcongr
    _ = ENNReal.ofReal ((N:ℝ) ^ (m+1) * (Real.exp (-(lamM * (((m+1:ℕ):ℝ) * Real.log (2 * N) + Q))) *
          ((∫ z, Real.exp (ψ z) ∂(oneLaw f t)) / 3) ^ (m+1))) :=
        ennreal_conv N (m+1) _ _ (Real.exp_pos _).le hM0

/-- Per-channel bound: the bad event of one channel has probability at most `exp(-Q)/3`. -/
lemma channel_bound {T₀ pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T₀ pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T₀ pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N)
    (F : GridCell → ℕ → Finset (Finset GridCell))
    (hFmem : ∀ (c : GridCell) (n : ℕ) (S : Finset GridCell), CubeConnected d S → c ∈ S →
      S.card = n → S ∈ F c n)
    (hFcard : ∀ (c : GridCell) (n : ℕ), (F c n).card ≤ 27 ^ (2 * n + 1))
    (c₀ K : ℝ) (hK : K = Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖))
    (hKc : K * c₀ ^ 3 ≤ 1) (hNd : (N:ℝ) * d ^ 3 = c₀ ^ 3) (lamN lamM Q : ℝ)
    (hlamN : 729 * Real.exp (1 - lamN) ≤ 1 / 100) (hlamM : 1 ≤ lamM) (hQ : 0 ≤ Q)
    (hM : 4 * (∫ z, Real.exp (ψ z) ∂(oneLaw f t)) ≤ 3 * Real.exp (lamM * Real.log 2)) :
    (Measure.pi fun _ : Fin N => oneLaw f t)
        (chanBad d ψ N lamN lamM (Real.log (2 * N)) Q) ≤ ENNReal.ofReal (Real.exp (-Q) / 3) := by
  classical
  have hM0 : 0 ≤ ∫ z, Real.exp (ψ z) ∂(oneLaw f t) :=
    integral_nonneg fun z => (Real.exp_pos _).le
  have h1 : ∀ m : ℕ, (1/4:ℝ) ^ (m+1) * Real.exp (-Q) = (1/4 * Real.exp (-Q)) * (1/4:ℝ) ^ m :=
    fun m => by ring
  have hsum : Summable (fun m : ℕ => (1/4:ℝ) ^ (m+1) * Real.exp (-Q)) := by
    simp_rw [h1]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeo : ∑' m : ℕ, (1/4:ℝ) ^ (m+1) * Real.exp (-Q) = Real.exp (-Q) / 3 := by
    simp_rw [h1]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hnull : (Measure.pi fun _ : Fin N => oneLaw f t)
      {Z : Config N | ¬ ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n} = 0 :=
    ae_iff.1 (productLaw_grid_null hf ht N d)
  have hsub : chanBad d ψ N lamN lamM (Real.log (2 * N)) Q ⊆
      (⋃ (m : ℕ) (i : Fin (m+1) → Fin N) (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ),
        ⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) ∪
      {Z : Config N | ¬ ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n} := by
    intro Z hZ'
    by_cases hoff : ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n
    · left
      obtain ⟨m, i, c, k, cells, hinj, hcells, hexp⟩ :=
        chanBad_cover hd ψ lamN lamM (Real.log (2 * N)) Q hQ (by linarith) F hFmem Z hoff hZ'
      have hmem : cells ∈ famFinset d F c k := Fintype.mem_piFinset.2 hcells
      refine Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨c,
        Set.mem_iUnion.2 ⟨k, ?_⟩⟩⟩⟩
      exact Set.mem_iUnion₂_of_mem hmem ⟨hinj, hexp⟩
    · right
      exact hoff
  calc (Measure.pi fun _ : Fin N => oneLaw f t) (chanBad d ψ N lamN lamM (Real.log (2 * N)) Q)
      ≤ (Measure.pi fun _ : Fin N => oneLaw f t) ((⋃ (m : ℕ) (i : Fin (m+1) → Fin N)
          (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ),
            ⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) ∪
          {Z : Config N | ¬ ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n}) :=
        measure_mono hsub
    _ ≤ (Measure.pi fun _ : Fin N => oneLaw f t) (⋃ (m : ℕ) (i : Fin (m+1) → Fin N)
          (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ),
            ⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) +
        (Measure.pi fun _ : Fin N => oneLaw f t)
          {Z : Config N | ¬ ∀ (j : Fin N) (k : Fin 3) (n : ℤ), (Z j).1 k ≠ d * n} :=
        measure_union_le _ _
    _ = (Measure.pi fun _ : Fin N => oneLaw f t) (⋃ (m : ℕ) (i : Fin (m+1) → Fin N)
          (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ),
            ⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) := by
        rw [hnull, add_zero]
    _ ≤ ∑' m : ℕ, (Measure.pi fun _ : Fin N => oneLaw f t) (⋃ (i : Fin (m+1) → Fin N)
          (c : Fin (m+1) → GridCell) (k : Fin (m+1) → ℕ),
            ⋃ cells ∈ famFinset d F c k, famEv d ψ lamN lamM (Real.log (2 * N)) Q i c cells) :=
        measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((N:ℝ) ^ (m+1) * (Real.exp (-(lamM * (((m+1:ℕ):ℝ) *
            Real.log (2 * N) + Q))) * ((∫ z, Real.exp (ψ z) ∂(oneLaw f t)) / 3) ^ (m+1))) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        refine ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i =>
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun c => measure_iUnion_le _))).trans ?_
        exact level_bound hf ht hψm hψ hd hN F hFcard c₀ K hK hKc hNd lamN lamM Q hlamN hM m
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1/4:ℝ) ^ (m+1) * Real.exp (-Q)) :=
        ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal
          (real_m_bound (m := m) hN hlamM hQ hM0 hM)
    _ = ENNReal.ofReal (∑' m : ℕ, (1/4:ℝ) ^ (m+1) * Real.exp (-Q)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum).symm
    _ = ENNReal.ofReal (Real.exp (-Q) / 3) := by rw [hgeo]

end RepulsiveChaos

module

public import RieszChaos.ProofsB.SignCore.SgqBasic
public import RieszChaos.ProofsB.SignCore.Sgq1
public import RieszChaos.ProofsB.SignCore.Sgq7

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Q9 helper: the first component of a class is smooth on `U`. -/
theorem sgq9_smooth {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
    {b : P → ℝ} {m : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}
    (h : SgqCl U W b m E g) (p : P) : ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p) := by
  cases m with
  | zero => exact h.1 p
  | succ m => exact h.1.1 p

/-- Lowering the level of a class. -/
theorem sgq9_lower {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
    {b : P → ℝ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ} (m n : ℕ) (hn : m ≤ n) :
    SgqCl U W b n E g → SgqCl U W b m E g := by
  induction n, hn using Nat.le_induction with
  | base => exact id
  | succ n _ ih => exact fun h => ih (sgq0_mono_m h)

/-- Replacing the weight by the constant `1` (using `W ≤ 1`) and any set of blocks. -/
theorem sgq9_conv {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
    {b : P → ℝ} (hb : ∀ p, 0 ≤ b p) (hW : ∀ p, ∀ x ∈ U p, ∀ E, W p E x ≤ 1) (m : ℕ) :
    ∀ (E E' : Finset ι) (g : P → (ι × κ → ℝ) → ℝ),
      SgqCl U W b m E g → SgqCl U (fun _ _ _ => 1) b m E' g := by
  induction m with
  | zero =>
    intro E E' g h
    obtain ⟨hs, C, hC0, hC⟩ := h
    exact ⟨hs, C, hC0, fun p x hx => le_trans (hC p x hx)
      (mul_le_mul_of_nonneg_left (hW p x hx E) (mul_nonneg hC0 (hb p)))⟩
  | succ m ih =>
    intro E E' g h
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    refine ⟨⟨hs, C, hC0, fun p x hx => le_trans (hC p x hx)
      (mul_le_mul_of_nonneg_left (hW p x hx E) (mul_nonneg hC0 (hb p)))⟩, fun c => ?_⟩
    exact ih _ _ _ (hd c)

/-- The constant weight `1` is a weight. -/
theorem sgq9_wone {U : P → Set (ι × κ → ℝ)} (hU : ∀ p, IsOpen (U p)) :
    SgqWeight U (fun _ _ _ => (1 : ℝ)) :=
  { isOpen := hU
    nonneg := fun _ _ _ => zero_le_one
    one := fun _ _ _ _ => rfl
    mul := ⟨1, zero_le_one, fun _ _ _ _ _ _ => by simp⟩
    mono := ⟨1, zero_le_one, fun _ _ _ _ _ _ => by simp⟩ }

/-- Products of the amplitude `ψ` with the factors `Δ e`, all in the constant-weight class
on `univ`. -/
theorem sgq9_prod {U : P → Set (ι × κ → ℝ)} (hU : ∀ p, IsOpen (U p)) {m : ℕ}
    {ψ : P → (ι × κ → ℝ) → ℝ} (hψ : SgqCl U (fun _ _ _ => 1) (fun _ => 1) m Finset.univ ψ)
    {Δ : ι → P → (ι × κ → ℝ) → ℝ}
    (hΔ : ∀ e, SgqCl U (fun _ _ _ => 1) (fun _ => 1) m Finset.univ (Δ e))
    (s : Finset ι) :
    SgqCl U (fun _ _ _ => 1) (fun _ => 1) m Finset.univ
      (fun p x => ψ p x * ∏ e ∈ s, Δ e p x) := by
  induction s using Finset.induction_on with
  | empty => simpa using hψ
  | @insert a s ha ih =>
    have hf : (fun p x => ψ p x * ∏ e ∈ insert a s, Δ e p x)
        = (fun p x => (ψ p x * ∏ e ∈ s, Δ e p x) * Δ a p x) := by
      funext p x
      rw [Finset.prod_insert ha]
      ring
    have hE : (Finset.univ ∩ Finset.univ : Finset ι).Nonempty := ⟨a, by simp⟩
    have key := sgq_mul (sgq9_wone hU) (b₁ := fun _ => 1) (b₂ := fun _ => 1)
      (fun _ => zero_le_one) (fun _ => zero_le_one) hE ih (hΔ a)
    simp only [mul_one, Finset.union_self] at key
    rw [hf]
    exact key

/-- The locality of one adjoint step: it depends only on the values on an open set. -/
theorem sgq9_adj_congr (A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ) (l : (ι × κ → ℝ) → ℝ)
    (e : ι × κ) {V : Set (ι × κ → ℝ)} (hV : IsOpen V) {φ₁ φ₂ : (ι × κ → ℝ) → ℝ}
    (h : ∀ y ∈ V, φ₁ y = φ₂ y) {x : ι × κ → ℝ} (hx : x ∈ V) :
    sgqAdj A l e φ₁ x = sgqAdj A l e φ₂ x := by
  have hs : ∀ c : ι × κ, sgqPd c (fun y => (A y)⁻¹ c e * φ₁ y) x
      = sgqPd c (fun y => (A y)⁻¹ c e * φ₂ y) x := fun c =>
    sgq0_pd_congr hV (fun y hy => by simp only [h y hy]) hx c
  unfold sgqAdj
  rw [h x hx]
  simp only [hs]

/-- The locality of the successive adjoints. -/
theorem sgq9_adjs_congr (A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ) (l : (ι × κ → ℝ) → ℝ)
    {V : Set (ι × κ → ℝ)} (hV : IsOpen V) (es : List (ι × κ)) :
    ∀ {φ₁ φ₂ : (ι × κ → ℝ) → ℝ}, (∀ y ∈ V, φ₁ y = φ₂ y) → ∀ {x : ι × κ → ℝ}, x ∈ V →
      sgqAdjs A l es φ₁ x = sgqAdjs A l es φ₂ x := by
  induction es with
  | nil => intro φ₁ φ₂ h x hx; exact h x hx
  | cons e es ih =>
    intro φ₁ φ₂ h x hx
    exact ih (fun y hy => sgq9_adj_congr A l e hV h hy) hx

/-- The support of the successive adjoints lies in the support of the amplitude. -/
theorem sgq9_supp {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {Y : (ι × κ → ℝ) → (ι × κ → ℝ)}
    (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U) {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x)
    (hdet : ∀ x ∈ U, IsUnit (A x).det) {l : (ι × κ → ℝ) → ℝ}
    (hl : ContDiffOn ℝ (⊤ : ℕ∞) l U) (es : List (ι × κ)) :
    ∀ {φ : (ι × κ → ℝ) → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ U → HasCompactSupport φ →
      tsupport φ ⊆ U → tsupport (sgqAdjs A l es φ) ⊆ tsupport φ := by
  induction es with
  | nil => intro φ _ _ _; exact subset_rfl
  | cons e es ih =>
    intro φ hφ hc hs
    obtain ⟨h1, h2, h3⟩ := sgq7_adj hU hY hA hdet hl e hφ hc hs
    exact (ih h1 h2 (h3.trans hs)).trans h3

/-- The price of the partitions is nonnegative. -/
theorem sgq9_price_nonneg {W : Finset ι → ℝ} (hW : ∀ E, 0 ≤ W E) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ sgqPrice W β := by
  unfold sgqPrice
  apply Finset.sum_nonneg
  intro Q _
  apply Finset.prod_nonneg
  intro E _
  split_ifs
  exacts [hβ, hW E]

/-- The pointwise bound of one term. -/
theorem sgq9_bd {g S e Q K C : ℝ} (he : 0 ≤ e) (hQ : 0 ≤ Q) (hS : |S| ≤ K * Q)
    (hK : K ≤ C) (hC : 0 ≤ C) :
    ENNReal.ofReal |g * S * e| ≤ ENNReal.ofReal C * ENNReal.ofReal (|g| * Q * e) := by
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hX : 0 ≤ |g| * Q * e := mul_nonneg (mul_nonneg (abs_nonneg g) hQ) he
  calc |g * S * e| = |g| * |S| * e := by rw [abs_mul, abs_mul, abs_of_nonneg he]
    _ ≤ |g| * (K * Q) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (abs_nonneg g)) he
    _ = K * (|g| * Q * e) := by ring
    _ ≤ C * (|g| * Q * e) := mul_le_mul_of_nonneg_right hK hX

end RieszChaos.ProofsB

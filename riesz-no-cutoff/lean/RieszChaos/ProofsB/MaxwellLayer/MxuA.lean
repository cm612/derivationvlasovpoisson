module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
set_option autoImplicit false

@[expose] public section

open Filter Finset

namespace RieszChaos.ProofsB.Mxw

/-! # The gliding hump, abstract form

The contradiction argument behind `StepUniform`, for an abstract good predicate `Gd N x C` on
symbols `x` of a type `E`. The axioms are the properties G1–G5 of the note, together with the
analytic closure of weighted series of symbols. -/

/-- The data and axioms of the abstract gliding hump: a good predicate with its linear,
monotone and crude properties, the fixed-symbol property, and the closure of weighted series. -/
structure MxuAxioms (E : Type) [AddCommGroup E] [Module ℝ E] where
  /-- The good predicate at index `N`. -/
  Gd : ℕ → E → ℝ → Prop
  /-- Admissible symbols (uniform polynomial bounds). -/
  Adm : E → Prop
  /-- Order-zero bound with a fixed exponent. -/
  Bd : ℝ → E → Prop
  /-- Weighted series of a family of symbols. -/
  Ser : (ℕ → ℝ) → (ℕ → E) → E
  /-- The crude constant `K(N)` of G4. -/
  K : ℕ → ℝ
  hK : ∀ N, 0 ≤ K N
  /-- G1: additivity. -/
  hadd : ∀ (N : ℕ) (x y : E) (c d : ℝ), Gd N x c → Gd N y d → Gd N (x + y) (c + d)
  /-- G2: homogeneity. -/
  hsmul : ∀ (N : ℕ) (x : E) (c r : ℝ), Gd N x c → Gd N (r • x) (|r| * c)
  /-- G3: monotonicity in the constant. -/
  hmono : ∀ (N : ℕ) (x : E) (c d : ℝ), 0 ≤ c → c ≤ d → Gd N x c → Gd N x d
  /-- G4: the crude bound with correction zero. -/
  hcrude : ∀ (N : ℕ) (x : E) (q : ℝ), 0 ≤ q → Adm x → Bd q x → Gd N x (K N * q)
  /-- G5: a fixed admissible symbol is good for all large `N`. -/
  hfix : ∀ x : E, Adm x → ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ N in atTop, Gd N x c
  hAdm0 : Adm 0
  hBd0 : ∀ q : ℝ, 0 ≤ q → Bd q 0
  /-- Closure of admissibility under weighted series with total weight at most one. -/
  hser_adm : ∀ (q : ℝ) (w : ℕ → ℝ) (b : ℕ → E), (∀ i, Adm (b i) ∧ Bd q (b i)) →
    (∀ i, 0 ≤ w i) → Summable w → ∑' i, w i ≤ 1 → Adm (Ser w b)
  /-- Order-zero bound of a weighted series. -/
  hser_bd : ∀ (q : ℝ) (w : ℕ → ℝ) (b : ℕ → E), 0 ≤ q → (∀ i, Adm (b i) ∧ Bd q (b i)) →
    (∀ i, 0 ≤ w i) → Summable w → Bd (q * ∑' i, w i) (Ser w b)
  /-- Splitting of a weighted series after `n` terms. -/
  hser_split : ∀ (q : ℝ) (w : ℕ → ℝ) (b : ℕ → E) (n : ℕ), (∀ i, Adm (b i) ∧ Bd q (b i)) →
    (∀ i, 0 ≤ w i) → Summable w →
    Ser w b = ∑ i ∈ range n, w i • b i + Ser (fun i => w (i + n)) (fun i => b (i + n))
  /-- A series with weights vanishing from `n` on is a finite sum. -/
  hser_fin : ∀ (q : ℝ) (w : ℕ → ℝ) (b : ℕ → E) (n : ℕ), (∀ i, Adm (b i) ∧ Bd q (b i)) →
    (∀ i, 0 ≤ w i) → Summable w → (∀ i, n ≤ i → w i = 0) →
    Ser w b = ∑ i ∈ range n, w i • b i

/-! ## Weights -/

/-- The weight of the `j`-th symbol: `2^{-(j+1)}` times the product of `1/(K(g i)+1)` for `i < j`. -/
noncomputable def mxuWt (K : ℕ → ℝ) (g : ℕ → ℕ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j + 1) * ∏ i ∈ range j, (1 / (K (g i) + 1))

/-- A product of factors in `[0,1]` is at most one. -/
lemma mxu_prod_le_one {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (j : ℕ) :
    ∏ i ∈ range j, f i ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ]
    have hP : 0 ≤ ∏ i ∈ range j, f i := prod_nonneg fun i _ => h0 i
    nlinarith [h0 j, h1 j]

/-- A product of factors in `[0,1]` over `range (k+m)` is at most the one over `range k`. -/
lemma mxu_prod_add_le {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (k m : ℕ) :
    ∏ i ∈ range (k + m), f i ≤ ∏ i ∈ range k, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, prod_range_succ]
    have hP : 0 ≤ ∏ i ∈ range (k + m), f i := prod_nonneg fun i _ => h0 i
    nlinarith [h0 (k + m), h1 (k + m)]

/-- The product over `range (j+1)` is at most the last factor. -/
lemma mxu_prod_succ_le {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (j : ℕ) :
    ∏ i ∈ range (j + 1), f i ≤ f j := by
  rw [prod_range_succ]
  have hle : ∏ i ∈ range j, f i ≤ 1 := mxu_prod_le_one h0 h1 j
  have hP : 0 ≤ ∏ i ∈ range j, f i := prod_nonneg fun i _ => h0 i
  nlinarith [h0 j]

lemma mxuWt_nonneg (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) (g : ℕ → ℕ) (j : ℕ) :
    0 ≤ mxuWt K g j := by
  unfold mxuWt
  refine mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_)
  have := hK (g i)
  positivity

lemma mxuWt_pos (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) (g : ℕ → ℕ) (j : ℕ) :
    0 < mxuWt K g j := by
  unfold mxuWt
  refine mul_pos (by positivity) (prod_pos fun i _ => ?_)
  have := hK (g i)
  positivity

lemma mxuWt_le (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) (g : ℕ → ℕ) (j : ℕ) :
    mxuWt K g j ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  unfold mxuWt
  have hle : ∏ i ∈ range j, (1 / (K (g i) + 1)) ≤ 1 := by
    apply mxu_prod_le_one (f := fun i => 1 / (K (g i) + 1))
    · intro i
      have := hK (g i)
      positivity
    · intro i
      have := hK (g i)
      rw [div_le_one (by linarith)]
      linarith
  calc (1 / 2 : ℝ) ^ (j + 1) * ∏ i ∈ range j, (1 / (K (g i) + 1))
      ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / 2 : ℝ) ^ (j + 1) := mul_one _

/-- Weights are congruent when the histories agree below `j`. -/
lemma mxuWt_congr (K : ℕ → ℝ) (g g' : ℕ → ℕ) (j : ℕ) (h : ∀ i < j, g i = g' i) :
    mxuWt K g j = mxuWt K g' j := by
  unfold mxuWt
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [h i (mem_range.1 hi)]

/-- A family of nonnegative weights bounded by `2^{-(i+1)}` is summable with total at most one. -/
lemma mxu_summable_le_one {w : ℕ → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∀ i, w i ≤ (1 / 2 : ℝ) ^ (i + 1)) :
    Summable w ∧ ∑' i, w i ≤ 1 := by
  have hs : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) := by
    simp only [pow_succ]
    exact summable_geometric_two.mul_right (1 / 2)
  have hw : Summable w := Summable.of_nonneg_of_le h0 h1 hs
  refine ⟨hw, ?_⟩
  calc ∑' i, w i ≤ ∑' i, (1 / 2 : ℝ) ^ (i + 1) := Summable.tsum_le_tsum h1 hw hs
    _ = 1 := by
        simp only [pow_succ]
        rw [tsum_mul_right, tsum_geometric_two]
        norm_num

/-- The tail of the weights after index `j` is bounded by `1/(K(g j)+1)`. -/
lemma mxuWt_tail_sum (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) (g : ℕ → ℕ) (j : ℕ) :
    ∑' i, mxuWt K g (i + (j + 1)) ≤ 1 / (K (g j) + 1) := by
  have hf0 : ∀ i, 0 ≤ 1 / (K (g i) + 1) := fun i => by
    have := hK (g i)
    positivity
  have hf1 : ∀ i, 1 / (K (g i) + 1) ≤ 1 := fun i => by
    have := hK (g i)
    rw [div_le_one (by linarith)]
    linarith
  have hterm : ∀ i, mxuWt K g (i + (j + 1)) ≤
      (1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)) * (1 / 2 : ℝ) ^ i := by
    intro i
    have hprod : ∏ x ∈ range (i + (j + 1)), (1 / (K (g x) + 1)) ≤ 1 / (K (g j) + 1) := by
      rw [add_comm i (j + 1)]
      exact (mxu_prod_add_le hf0 hf1 (j + 1) i).trans (mxu_prod_succ_le hf0 hf1 j)
    have hpow : (1 / 2 : ℝ) ^ (i + (j + 1) + 1) = (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ i := by
      rw [← pow_add]
      congr 1
      ring
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
    have hq : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 2) := by positivity
    unfold mxuWt
    rw [hpow]
    calc (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ i * ∏ x ∈ range (i + (j + 1)), (1 / (K (g x) + 1))
        ≤ (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ i * (1 / (K (g j) + 1)) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg hq hp)
      _ = (1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)) * (1 / 2 : ℝ) ^ i := by ring
  have hbig : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)) *
      (1 / 2 : ℝ) ^ i) :=
    summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)))
  have hsum1 : Summable (fun i : ℕ => mxuWt K g (i + (j + 1))) :=
    Summable.of_nonneg_of_le (fun i => mxuWt_nonneg K hK g _) hterm hbig
  calc ∑' i, mxuWt K g (i + (j + 1))
      ≤ ∑' i, (1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)) * (1 / 2 : ℝ) ^ i :=
        Summable.tsum_le_tsum hterm hsum1 hbig
    _ = (1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)) * 2 := by
        rw [tsum_mul_left, tsum_geometric_two]
    _ ≤ 1 / (K (g j) + 1) := by
        have hq : (1 / 2 : ℝ) ^ (j + 2) * 2 ≤ 1 := by
          have h2 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          norm_num at h2
          linarith
        have key : (1 / 2 : ℝ) ^ (j + 2) * (1 / (K (g j) + 1)) * 2 =
            (1 / (K (g j) + 1)) * ((1 / 2 : ℝ) ^ (j + 2) * 2) := by ring
        rw [key]
        exact mul_le_of_le_one_right (hf0 j) hq

/-! ## The padded partial sums -/

section Hump

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Weights of the partial sum of length `j`: the weights `mxuWt` below `j` and zero from `j` on. -/
noncomputable def mxuPw (K : ℕ → ℝ) (g : ℕ → ℕ) (j i : ℕ) : ℝ :=
  if i < j then mxuWt K g i else 0

/-- Symbols of the partial sum of length `j`: the symbols `a (g i)` below `j` and zero from `j` on. -/
def mxuPb (a : ℕ → E) (g : ℕ → ℕ) (j i : ℕ) : E :=
  if i < j then a (g i) else 0

/-- The partial sum of length `j` of the weighted family along the history `g`. -/
noncomputable def mxuPf (M : MxuAxioms E) (a : ℕ → E) (g : ℕ → ℕ) (j : ℕ) : E :=
  M.Ser (mxuPw M.K g j) (mxuPb a g j)

lemma mxuPw_nonneg (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) (g : ℕ → ℕ) (j i : ℕ) :
    0 ≤ mxuPw K g j i := by
  unfold mxuPw
  split_ifs
  · exact mxuWt_nonneg K hK g i
  · exact le_rfl

lemma mxuPw_le (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) (g : ℕ → ℕ) (j i : ℕ) :
    mxuPw K g j i ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  unfold mxuPw
  split_ifs
  · exact mxuWt_le K hK g i
  · positivity

lemma mxuPw_zero (K : ℕ → ℝ) (g : ℕ → ℕ) (j i : ℕ) (hi : j ≤ i) : mxuPw K g j i = 0 := by
  unfold mxuPw
  rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hi))]

lemma mxuPf_congr (M : MxuAxioms E) (a : ℕ → E) (g g' : ℕ → ℕ) (j : ℕ)
    (h : ∀ i < j, g i = g' i) : mxuPf M a g j = mxuPf M a g' j := by
  unfold mxuPf
  congr 1
  · funext i
    unfold mxuPw
    split_ifs with hi
    · exact mxuWt_congr M.K g g' i (fun i' hi' => h i' (hi'.trans hi))
    · rfl
  · funext i
    unfold mxuPb
    split_ifs with hi
    · rw [h i hi]
    · rfl

/-- The hump: the good predicate cannot hold for all weighted families. -/
theorem mxu_hump (M : MxuAxioms E) (a : ℕ → E) (q₀ : ℝ) (hq₀ : 0 ≤ q₀)
    (hfam : ∀ n, M.Adm (a n) ∧ M.Bd q₀ (a n))
    (hgood : ∀ C : ℝ, 0 ≤ C → ∃ᶠ N in atTop, ¬ M.Gd N (a N) C) : False := by
  have hK := M.hK
  -- admissibility and the fixed-symbol constants of the padded sums
  have hPadFam : ∀ (g : ℕ → ℕ) (j i : ℕ), M.Adm (mxuPb a g j i) ∧ M.Bd q₀ (mxuPb a g j i) := by
    intro g j i
    unfold mxuPb
    split_ifs
    · exact hfam _
    · exact ⟨M.hAdm0, M.hBd0 _ hq₀⟩
  have hPfAdm : ∀ (g : ℕ → ℕ) (j : ℕ), M.Adm (mxuPf M a g j) := by
    intro g j
    obtain ⟨hs, hsum⟩ := mxu_summable_le_one (mxuPw_nonneg M.K hK g j) (mxuPw_le M.K hK g j)
    exact M.hser_adm q₀ _ _ (hPadFam g j) (mxuPw_nonneg M.K hK g j) hs hsum
  -- the constants and thresholds of G5, as functions of the symbol
  have key : ∀ x : E, ∃ c : ℝ, ∃ t : ℕ, 0 ≤ c ∧ (M.Adm x → ∀ n, t ≤ n → M.Gd n x c) := by
    intro x
    by_cases hx : M.Adm x
    · obtain ⟨c, hc0, hc⟩ := M.hfix x hx
      obtain ⟨t, ht⟩ := eventually_atTop.1 hc
      exact ⟨c, t, hc0, fun _ n hn => ht n hn⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hx⟩
  choose cF tF hc0 hcF using key
  -- the next index, chosen after any history (only the entries below `j` are used)
  have key2 : ∀ (g : ℕ → ℕ) (j : ℕ), ∃ n : ℕ, (∀ i < j, g i < n) ∧ j < n ∧
      tF (mxuPf M a g j) ≤ n ∧
      ¬ M.Gd n (a n) ((j + 1 + cF (mxuPf M a g j) + q₀) / mxuWt M.K g j) := by
    intro g j
    have hC : 0 ≤ (j + 1 + cF (mxuPf M a g j) + q₀) / mxuWt M.K g j := by
      apply div_nonneg
      · have h1 := hc0 (mxuPf M a g j)
        have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      · exact (mxuWt_nonneg M.K M.hK g j)
    obtain ⟨b, hb, hbn⟩ := frequently_atTop.1 (hgood _ hC)
      (tF (mxuPf M a g j) + (∑ i ∈ range j, g i) + j + 1)
    refine ⟨b, fun i hi => ?_, by omega, by omega, hbn⟩
    have := Finset.single_le_sum (f := g) (fun i _ => Nat.zero_le _) (mem_range.2 hi)
    omega
  choose nxt hnxt using key2
  obtain ⟨hist, h0, hsucc⟩ : ∃ hist : ℕ → ℕ → ℕ, (hist 0 = fun _ => 0) ∧
      ∀ m, hist (m + 1) = Function.update (hist m) m (nxt (hist m) m) :=
    ⟨fun m => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun m h => Function.update h m (nxt h m)) m, rfl, fun m => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ j, N j = nxt (hist j) j := ⟨_, fun _ => rfl⟩
  have hlt : ∀ j i, i < j → hist j i = N i := by
    intro j
    induction j with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ j ih =>
      intro i hi
      rw [hsucc j]
      by_cases h : i = j
      · subst h
        simp [hN]
      · rw [Function.update_of_ne h]
        exact ih i (by omega)
  have hspec : ∀ j, tF (mxuPf M a (hist j) j) ≤ N j ∧ j < N j ∧
      ¬ M.Gd (N j) (a (N j)) ((j + 1 + cF (mxuPf M a (hist j) j) + q₀) / mxuWt M.K (hist j) j) := by
    intro j
    obtain ⟨-, h2, h3, h4⟩ := hnxt (hist j) j
    rw [hN j]
    exact ⟨h3, h2, h4⟩
  have hPf_eq : ∀ j, mxuPf M a (hist j) j = mxuPf M a N j := fun j =>
    mxuPf_congr M a _ _ j (fun i hi => hlt j i hi)
  have hwt_eq : ∀ j, mxuWt M.K (hist j) j = mxuWt M.K N j := fun j =>
    mxuWt_congr M.K _ _ j (fun i hi => hlt j i hi)
  -- the limit symbol and its constants
  have hFam : ∀ i, M.Adm (a (N i)) ∧ M.Bd q₀ (a (N i)) := fun i => hfam _
  have hwn : ∀ i, 0 ≤ mxuWt M.K N i := fun i => mxuWt_nonneg M.K M.hK N i
  have hwle : ∀ i, mxuWt M.K N i ≤ (1 / 2 : ℝ) ^ (i + 1) := fun i => mxuWt_le M.K M.hK N i
  obtain ⟨hsW, hsW1⟩ := mxu_summable_le_one hwn hwle
  have hAadm : M.Adm (M.Ser (fun i => mxuWt M.K N i) (fun i => a (N i))) :=
    M.hser_adm q₀ _ _ hFam hwn hsW hsW1
  obtain ⟨cA, hcA0, hcA⟩ := M.hfix _ hAadm
  obtain ⟨TA, hTA⟩ := eventually_atTop.1 hcA
  obtain ⟨j, hjTA, hjc⟩ : ∃ j : ℕ, TA ≤ j ∧ cA ≤ j :=
    ⟨max TA ⌈cA⌉₊, le_max_left _ _,
      (Nat.le_ceil cA).trans (by exact_mod_cast le_max_right _ _)⟩
  -- splitting of the limit symbol at index `j`
  have hPadFam' : ∀ i, M.Adm (mxuPb a N j i) ∧ M.Bd q₀ (mxuPb a N j i) := hPadFam N j
  have hpadS := mxu_summable_le_one (mxuPw_nonneg M.K M.hK N j) (mxuPw_le M.K M.hK N j)
  have hfin : mxuPf M a N j = ∑ i ∈ range j, mxuWt M.K N i • a (N i) := by
    unfold mxuPf
    rw [M.hser_fin q₀ _ _ j hPadFam' (mxuPw_nonneg M.K M.hK N j) hpadS.1
      (fun i hi => mxuPw_zero M.K N j i hi)]
    apply sum_congr rfl
    intro i hi
    simp [mxuPw, mxuPb, mem_range.1 hi]
  have hpart : M.Ser (fun i => mxuWt M.K N i) (fun i => a (N i)) =
      mxuPf M a N j + mxuWt M.K N j • a (N j) +
        M.Ser (fun i => mxuWt M.K N (i + (j + 1))) (fun i => a (N (i + (j + 1)))) := by
    rw [M.hser_split q₀ _ _ (j + 1) hFam hwn hsW, sum_range_succ, hfin]
  have hsh : ∀ i, M.Adm (a (N (i + (j + 1)))) ∧ M.Bd q₀ (a (N (i + (j + 1)))) :=
    fun i => hFam _
  have htne : ∀ i, 0 ≤ mxuWt M.K N (i + (j + 1)) := fun i => hwn _
  have hsumShift : Summable (fun i => mxuWt M.K N (i + (j + 1))) :=
    (summable_nat_add_iff (j + 1)).2 hsW
  have htail := mxuWt_tail_sum M.K M.hK N j
  have hK0 := M.hK (N j)
  have hf1 : 1 / (M.K (N j) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hT_bd := M.hser_bd q₀ _ _ hq₀ hsh htne hsumShift
  have ht0 : 0 ≤ ∑' i, mxuWt M.K N (i + (j + 1)) := tsum_nonneg htne
  have hT_adm := M.hser_adm q₀ _ _ hsh htne hsumShift (by linarith)
  have hKt : M.K (N j) * (∑' i, mxuWt M.K N (i + (j + 1))) ≤ 1 := by
    calc M.K (N j) * (∑' i, mxuWt M.K N (i + (j + 1)))
        ≤ M.K (N j) * (1 / (M.K (N j) + 1)) := mul_le_mul_of_nonneg_left htail hK0
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]
        linarith
  have hTG : M.Gd (N j) (M.Ser (fun i => mxuWt M.K N (i + (j + 1)))
      (fun i => a (N (i + (j + 1))))) q₀ := by
    refine M.hmono (N j) _ _ q₀ (mul_nonneg hK0 (mul_nonneg hq₀ ht0)) ?_
      (M.hcrude (N j) _ (q₀ * ∑' i, mxuWt M.K N (i + (j + 1))) (mul_nonneg hq₀ ht0) hT_adm hT_bd)
    calc M.K (N j) * (q₀ * ∑' i, mxuWt M.K N (i + (j + 1)))
        = q₀ * (M.K (N j) * ∑' i, mxuWt M.K N (i + (j + 1))) := by ring
      _ ≤ q₀ * 1 := mul_le_mul_of_nonneg_left hKt hq₀
      _ = q₀ := mul_one _
  have hPfAdmN : M.Adm (mxuPf M a N j) := hPfAdm N j
  have hPG : M.Gd (N j) (mxuPf M a N j) (cF (mxuPf M a N j)) := by
    have := hcF (mxuPf M a (hist j) j) (hPfAdm _ _) (N j) (hspec j).1
    rwa [hPf_eq j] at this
  have hA' := hTA (N j) (hjTA.trans (hspec j).2.1.le)
  have hneg1 : M.Gd (N j) ((-1 : ℝ) • mxuPf M a N j) (cF (mxuPf M a N j)) := by
    have := M.hsmul (N j) _ _ (-1) hPG
    simpa using this
  have hneg2 : M.Gd (N j) ((-1 : ℝ) • M.Ser (fun i => mxuWt M.K N (i + (j + 1)))
      (fun i => a (N (i + (j + 1))))) q₀ := by
    have := M.hsmul (N j) _ _ (-1) hTG
    simpa using this
  have hsum3 := M.hadd (N j) _ _ _ _ (M.hadd (N j) _ _ _ _ hA' hneg1) hneg2
  have heq : M.Ser (fun i => mxuWt M.K N i) (fun i => a (N i)) + (-1 : ℝ) • mxuPf M a N j +
      (-1 : ℝ) • M.Ser (fun i => mxuWt M.K N (i + (j + 1))) (fun i => a (N (i + (j + 1)))) =
      mxuWt M.K N j • a (N j) := by
    rw [hpart]
    module
  rw [heq] at hsum3
  have hwpos : 0 < mxuWt M.K N j := mxuWt_pos M.K M.hK N j
  have hGood := M.hsmul (N j) _ _ (mxuWt M.K N j)⁻¹ hsum3
  rw [inv_smul_smul₀ hwpos.ne', abs_of_pos (inv_pos.2 hwpos), ← div_eq_inv_mul] at hGood
  have hbound : (cA + cF (mxuPf M a N j) + q₀) / mxuWt M.K N j ≤
      ((j : ℝ) + 1 + cF (mxuPf M a N j) + q₀) / mxuWt M.K N j := by
    apply div_le_div_of_nonneg_right _ hwpos.le
    have : (j : ℝ) ≥ cA := hjc
    linarith
  have hnonneg : 0 ≤ cA + cF (mxuPf M a N j) + q₀ := by
    have := hc0 (mxuPf M a N j)
    linarith
  have hfinal := M.hmono (N j) _ _ _ (div_nonneg hnonneg hwpos.le) hbound hGood
  have hnot := (hspec j).2.2
  rw [hPf_eq j, hwt_eq j] at hnot
  exact hnot hfinal

end Hump

end RieszChaos.ProofsB.Mxw

module

public import ThermalChaos.Stop.Flux.TwoPairs
public import ThermalChaos.Stop.Flux.TwoPairsDet
public import ThermalChaos.Stop.Maxwell
public import ThermalChaos.Stop.Shared.MarkedPairAssembly

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- One conditioning step: integrate out the pair `(a,b)` over `markLawOn S`, when not both endpoints lie in `S`. -/
theorem tpp_pair_step (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    {N : ℕ} (P : (Fin N → Position g) → ℝ≥0∞) (W : Position g → Position g → ℝ≥0∞)
    (hmP : Measurable P) (hmW : Measurable (Function.uncurry W))
    (hsym : ∀ x y, W x y = W y x)
    (C B : ℝ≥0∞) (a b : Fin N) (hab : a ≠ b) (S : Finset (Fin N)) (u : Fin N → Position g)
    (hS : ¬ (a ∈ S ∧ b ∈ S))
    (hrow : ∀ x, ∫⁻ X, P X ∂markLawOn g ρ (insert b (insert a S)) x ≤ C)
    (hball : ∀ x, ∫⁻ y, W x y ∂mu g ρ ≤ B) :
    ∫⁻ X, P X * W (X a) (X b) ∂markLawOn g ρ S u ≤ C * B := by
  by_cases ha : a ∈ S
  · have hb : b ∉ S := fun hb => hS ⟨ha, hb⟩
    refine mark_pair_one_free g Cρ ρ hρ P W hmP hmW C B a b hab S u ha hb ?_ hball
    intro x
    rw [← Finset.insert_eq_of_mem ha]
    exact hrow x
  · by_cases hb : b ∈ S
    · have hfun : (fun X : Fin N → Position g => P X * W (X a) (X b))
          = fun X => P X * W (X b) (X a) := funext fun X => by rw [hsym]
      rw [hfun]
      refine mark_pair_one_free g Cρ ρ hρ P W hmP hmW C B b a hab.symm S u hb ha ?_ hball
      intro x
      rw [← Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hb)]
      exact hrow x
    · refine mark_pair_two_free g Cρ ρ hρ P W hmP hmW C B a b hab S u ha hb ?_ hball
      intro x
      exact hrow x

/-- Row bound: the row function `Pfun` integrated over a set of at most `6` marks is uniformly bounded. -/
theorem tpp_row (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ R : ℝ, 0 < R ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ S : Finset (Fin N), S.card ≤ 6 → ∀ u : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ S u ≤ ENNReal.ofReal R := by
  choose Ck hCk N0 hN0 using hrow.2.2.1
  refine ⟨∑ k ∈ Finset.range 7, Ck k, ?_, Finset.sup (Finset.range 7) N0, ?_⟩
  · exact Finset.sum_pos (fun k _ => hCk k) ⟨0, by simp⟩
  intro ρ hρ N hN hN2 S hS u
  have hm : S.card ∈ Finset.range 7 := Finset.mem_range.2 (by omega)
  have hNm : N0 S.card ≤ N := (Finset.le_sup hm).trans hN
  have hkN : S.card ≤ N := by
    have := Finset.card_le_univ S
    simp at this
    omega
  have hle : Ck S.card ≤ ∑ k ∈ Finset.range 7, Ck k :=
    Finset.single_le_sum (fun k _ => (hCk k).le) hm
  refine (marked_P_row g s β a Cρ hβ ρ hρ N S u ?_ ?_ (Ck S.card) ?_ rfl).trans
    (ENNReal.ofReal_le_ofReal hle)
  · exact (hKernel_meas_even g hg a hrow.1 hrow.2.1 N).1
  · exact (hKernel_meas_even g hg a hrow.1 hrow.2.1 N).2
  · intro u'
    exact hN0 S.card ρ hρ N hNm hkN u' (s.val * β) (sign_beta_bound s β hβ)

theorem tpp_card4 {N : ℕ} (a b c d : Fin N) :
    (insert a (insert b (insert c (insert d (∅ : Finset (Fin N)))))).card ≤ 4 := by
  have h1 := Finset.card_insert_le a (insert b (insert c (insert d (∅ : Finset (Fin N)))))
  have h2 := Finset.card_insert_le b (insert c (insert d (∅ : Finset (Fin N))))
  have h3 := Finset.card_insert_le c (insert d (∅ : Finset (Fin N)))
  have h4 := Finset.card_insert_le d (∅ : Finset (Fin N))
  simp only [Finset.card_empty] at h4
  omega

theorem tpp_card6 {N : ℕ} (p q : Fin N) (S : Finset (Fin N)) (hS : S.card ≤ 4) :
    (insert q (insert p S)).card ≤ 6 := by
  have h1 := Finset.card_insert_le q (insert p S)
  have h2 := Finset.card_insert_le p S
  omega

/-- Two-pair integral: `∫ P W'(X_k,X_l) W(X_i,X_j)` over the full product, for distinct pairs. -/
theorem tpp_two (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    {N : ℕ} (P : (Fin N → Position g) → ℝ≥0∞) (W W' : Position g → Position g → ℝ≥0∞)
    (hmP : Measurable P) (hmW : Measurable (Function.uncurry W))
    (hmW' : Measurable (Function.uncurry W'))
    (hsym : ∀ x y, W x y = W y x) (hsym' : ∀ x y, W' x y = W' y x)
    (R B B' : ℝ≥0∞) (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ¬((k = i ∨ k = j) ∧ (l = i ∨ l = j)))
    (hR : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x, ∫⁻ X, P X ∂markLawOn g ρ T x ≤ R)
    (hB : ∀ x, ∫⁻ y, W x y ∂mu g ρ ≤ B) (hB' : ∀ x, ∫⁻ y, W' x y ∂mu g ρ ≤ B')
    (u : Fin N → Position g) :
    ∫⁻ X, P X * W' (X k) (X l) * W (X i) (X j) ∂markLawOn g ρ ∅ u ≤ R * B' * B := by
  have hk : Measurable (fun X : Fin N → Position g => (X k, X l)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply l)
  have hi : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmP' : Measurable (fun X : Fin N → Position g => P X * W' (X k) (X l)) :=
    hmP.mul (hmW'.comp hk)
  have h1 : ∀ x, ∫⁻ X, P X * W' (X k) (X l) ∂markLawOn g ρ (insert j (insert i ∅)) x ≤ R * B' := by
    intro x
    refine tpp_pair_step g Cρ ρ hρ P W' hmP hmW' hsym' R B' k l hkl _ x ?_ ?_ hB'
    · intro h
      apply hne
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h
      tauto
    · intro x'
      exact hR _ ((tpp_card4 l k j i).trans (by norm_num)) x'
  exact tpp_pair_step g Cρ ρ hρ (fun X => P X * W' (X k) (X l)) W hmP' hmW hsym (R * B') B i j hij
    ∅ u (by simp) (fun x => h1 x) hB

/-- Three-pair integral with one "outer" pair `e = (p,q)` having an endpoint outside `{i,j,k,l}`. -/
theorem tpp_three (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    {N : ℕ} (P : (Fin N → Position g) → ℝ≥0∞) (W1 W' W : Position g → Position g → ℝ≥0∞)
    (hmP : Measurable P) (hmW1 : Measurable (Function.uncurry W1))
    (hmW' : Measurable (Function.uncurry W')) (hmW : Measurable (Function.uncurry W))
    (hsym1 : ∀ x y, W1 x y = W1 y x) (hsym' : ∀ x y, W' x y = W' y x)
    (hsym : ∀ x y, W x y = W y x)
    (R B1 B' B : ℝ≥0∞) (i j k l p q : Fin N) (hij : i ≠ j) (hkl : k ≠ l) (hpq : p ≠ q)
    (hne : ¬((k = i ∨ k = j) ∧ (l = i ∨ l = j)))
    (hout : ¬((p = i ∨ p = j ∨ p = k ∨ p = l) ∧ (q = i ∨ q = j ∨ q = k ∨ q = l)))
    (hR : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x, ∫⁻ X, P X ∂markLawOn g ρ T x ≤ R)
    (hB1 : ∀ x, ∫⁻ y, W1 x y ∂mu g ρ ≤ B1) (hB' : ∀ x, ∫⁻ y, W' x y ∂mu g ρ ≤ B')
    (hB : ∀ x, ∫⁻ y, W x y ∂mu g ρ ≤ B)
    (u : Fin N → Position g) :
    ∫⁻ X, P X * W1 (X p) (X q) * W' (X k) (X l) * W (X i) (X j) ∂markLawOn g ρ ∅ u
      ≤ R * B1 * B' * B := by
  have hp : Measurable (fun X : Fin N → Position g => (X p, X q)) :=
    (measurable_pi_apply p).prodMk (measurable_pi_apply q)
  have hk : Measurable (fun X : Fin N → Position g => (X k, X l)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply l)
  have hmP2 : Measurable (fun X : Fin N → Position g => P X * W1 (X p) (X q)) :=
    hmP.mul (hmW1.comp hp)
  have hS3 : ¬ (p ∈ insert l (insert k (insert j (insert i (∅ : Finset (Fin N))))) ∧
      q ∈ insert l (insert k (insert j (insert i (∅ : Finset (Fin N)))))) := by
    intro h
    apply hout
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    tauto
  have h3 : ∀ x, ∫⁻ X, P X * W1 (X p) (X q) ∂markLawOn g ρ
      (insert l (insert k (insert j (insert i (∅ : Finset (Fin N)))))) x ≤ R * B1 := by
    intro x
    refine tpp_pair_step g Cρ ρ hρ P W1 hmP hmW1 hsym1 R B1 p q hpq _ x hS3 ?_ hB1
    intro x'
    exact hR _ (tpp_card6 p q _ (tpp_card4 l k j i)) x'
  have h2 : ∀ x, ∫⁻ X, P X * W1 (X p) (X q) * W' (X k) (X l) ∂markLawOn g ρ
      (insert j (insert i (∅ : Finset (Fin N)))) x ≤ R * B1 * B' := by
    intro x
    refine tpp_pair_step g Cρ ρ hρ (fun X => P X * W1 (X p) (X q)) W' hmP2 hmW' hsym' (R * B1) B'
      k l hkl _ x ?_ ?_ hB'
    · intro h
      apply hne
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h
      tauto
    · exact h3
  have hmP1 : Measurable (fun X : Fin N → Position g => P X * W1 (X p) (X q) * W' (X k) (X l)) :=
    hmP2.mul (hmW'.comp hk)
  exact tpp_pair_step g Cρ ρ hρ (fun X => P X * W1 (X p) (X q) * W' (X k) (X l)) W hmP1 hmW hsym
    (R * B1 * B') B i j hij ∅ u (by simp) (fun x => h2 x) hB

/-- Indicator of distance `≤ 3q`, as an `ℝ≥0∞` kernel. -/
noncomputable def tppW0 (g : Geometry) (N : ℕ) (x y : Position g) : ℝ≥0∞ :=
  if distance g x.val y.val ≤ 3 * q N then 1 else 0

theorem tppW0_meas (g : Geometry) (N : ℕ) : Measurable (Function.uncurry (tppW0 g N)) := by
  have he : (fun z : Position g×Position g=>distance g z.1.val z.2.val)=(fun z=>distance g (z.1.val-z.2.val) 0) := by
    funext z; cases g <;> simp [distance]
  have hd : Measurable (fun z : Position g×Position g=>distance g z.1.val z.2.val) := by
    rw [he]
    exact (ballDistance_meas g).comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))
  exact Measurable.ite (measurableSet_le hd measurable_const) measurable_const measurable_const

theorem tppW0_symm (g : Geometry) (N : ℕ) (x y : Position g) : tppW0 g N x y = tppW0 g N y x := by
  unfold tppW0
  rw [show distance g y.val x.val = distance g x.val y.val from GreenProofs.gf_symm g y.val x.val]

theorem tppW0_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 6 ≤ N → ∀ x : Position g,
        ∫⁻ y, tppW0 g N x y ∂mu g ρ ≤ ENNReal.ofReal (K0 * q N ^ 3) := by
  obtain ⟨C, hC, hb⟩ := ball_integral g hg Cρ hCρ 0 le_rfl (by norm_num)
  refine ⟨27 * C, by positivity, ?_⟩
  intro ρ hρ N hN x
  have hN6 : (6:ℝ) ≤ N := by exact_mod_cast hN
  have hq : q N ≤ 1 / 6 := by
    unfold q
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN6
  have hq0 : 0 < q N := by unfold q; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  have hb3 := hb ρ hρ (3 * q N) (by positivity) (by linarith) x
  have hfun : ∀ y, tppW0 g N x y = Set.indicator {y : Position g | distance g x.val y.val ≤ 3 * q N}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y := by
    intro y
    unfold tppW0 Set.indicator
    simp only [Set.mem_setOf_eq, neg_zero, Real.rpow_zero, ENNReal.ofReal_one]
  simp_rw [hfun]
  refine hb3.trans (le_of_eq ?_)
  congr 1
  rw [show (3:ℝ) - 0 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring

theorem tpp_S_le (g : Geometry) (N : ℕ) (X : Fin N → Position g) :
    Sfun g X ≤ 1 + ∑ p : Fin N, ∑ r : Fin N,
      (if p < r then pairWeight g N 1 (X p) (X r) else 0) := by
  set T : ℝ := ∑ p : Fin N, ∑ r : Fin N, (if p < r then pairWeight g N 1 (X p) (X r) else 0) with hT
  have hTnn : 0 ≤ T := by
    apply Finset.sum_nonneg; intro p _
    apply Finset.sum_nonneg; intro r _
    split_ifs
    · exact pairWeight_nonneg g N 1 _ _
    · exact le_rfl
  have hterm : ∀ i j : Fin N, i < j → pairWeight g N 1 (X i) (X j) ≤ T := by
    intro i j hij
    have h1 : pairWeight g N 1 (X i) (X j) ≤ ∑ r : Fin N,
        (if i < r then pairWeight g N 1 (X i) (X r) else 0) := by
      refine (Finset.single_le_sum (f := fun r : Fin N =>
        (if i < r then pairWeight g N 1 (X i) (X r) else 0)) (fun r _ => ?_) (Finset.mem_univ j)).trans' ?_
      · split_ifs
        · exact pairWeight_nonneg g N 1 _ _
        · exact le_rfl
      · simp [hij]
    have h2 : ∑ r : Fin N, (if i < r then pairWeight g N 1 (X i) (X r) else 0) ≤ T := by
      refine Finset.single_le_sum (f := fun p : Fin N =>
        ∑ r : Fin N, (if p < r then pairWeight g N 1 (X p) (X r) else 0)) (fun p _ => ?_)
        (Finset.mem_univ i)
      apply Finset.sum_nonneg; intro r _
      split_ifs
      · exact pairWeight_nonneg g N 1 _ _
      · exact le_rfl
    exact h1.trans h2
  unfold Sfun
  apply max_le
  · linarith
  · apply Real.iSup_le
    · intro i
      apply Real.iSup_le
      · intro j
        split_ifs with hij
        · unfold pairDist
          by_cases hr : distance g (X i).val (X j).val < q N
          · have := hterm i j hij
            unfold pairWeight at this
            rw [if_pos hr, Real.rpow_one] at this
            have hpd : (if distance g (X i).val (X j).val < q N then (q N / distance g (X i).val (X j).val) else 0)
                = q N / distance g (X i).val (X j).val := if_pos hr
            linarith
          · have hqpos : 0 < q N := by unfold q; exact inv_pos.2 (Nat.cast_pos.2 i.pos)
            have hdpos : 0 < distance g (X i).val (X j).val := lt_of_lt_of_le hqpos (not_lt.1 hr)
            have hle1 : q N / distance g (X i).val (X j).val ≤ 1 :=
              (div_le_one hdpos).2 (not_lt.1 hr)
            linarith
        · exact by linarith
      · linarith
    · linarith

/-- Coordinate direction `m` of velocity space. -/
noncomputable def tppE (m : Fin 3) : Pos := EuclideanSpace.single m (1 : ℝ)

/-- Constant test field `d_n = 1_{n=p} e_m - 1_{n=q} e_m`, so that `∑_n ⟪d_n, v_n⟫ = v_p,m - v_q,m`. -/
noncomputable def tppD {N : ℕ} (p q : Fin N) (m : Fin 3) : Fin N → Pos :=
  fun n => (if n = p then (1 : ℝ) else 0) • tppE m - (if n = q then (1 : ℝ) else 0) • tppE m

theorem tpp_norm_le (w : Pos) : ‖w‖ ≤ ∑ m : Fin 3, |w m| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h0 := abs_nonneg (w 0)
  have h1 := abs_nonneg (w 1)
  have h2 := abs_nonneg (w 2)
  rw [Real.sqrt_le_left (by positivity)]
  have : (w 0)^2 + (w 1)^2 + (w 2)^2 ≤ (|w 0| + |w 1| + |w 2|)^2 := by
    nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2), abs_mul_abs_self (w 0), abs_mul_abs_self (w 1),
      abs_mul_abs_self (w 2), mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  exact this

theorem tpp_inner_tppD {N : ℕ} (p q : Fin N) (m : Fin 3) (v : Fin N → Pos) :
    ∑ n, inner ℝ (tppD p q m n) (v n) = v p m - v q m := by
  simp only [tppD, inner_sub_left, real_inner_smul_left]
  rw [Finset.sum_sub_distrib]
  simp only [tppE, EuclideanSpace.inner_single_left, map_one, one_mul, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq', Finset.mem_univ]

theorem tpp_sum_sq_tppD {N : ℕ} (p q : Fin N) (m : Fin 3) :
    ∑ n, ‖tppD p q m n‖ ^ 2 ≤ 2 := by
  have hpt : ∀ n, ‖tppD p q m n‖ ^ 2 ≤ (if n = p then (1:ℝ) else 0) + (if n = q then (1:ℝ) else 0) := by
    intro n
    simp only [tppD]
    have hE : ‖tppE m‖ = 1 := by simp [tppE, PiLp.norm_single]
    rw [← sub_smul, norm_smul, hE]
    split_ifs <;> norm_num
  calc ∑ n, ‖tppD p q m n‖ ^ 2
      ≤ ∑ n : Fin N, ((if n = p then (1:ℝ) else 0) + (if n = q then (1:ℝ) else 0)) :=
        Finset.sum_le_sum fun n _ => hpt n
    _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
    _ ≤ 2 := le_rfl

theorem tpp_sub_ne {N : ℕ} {i j k l : Fin N} (hij : i < j) (hkl : k < l) (h : ¬(i = k ∧ j = l)) :
    ¬((k = i ∨ k = j) ∧ (l = i ∨ l = j)) := by
  rintro ⟨h1, h2⟩
  apply h
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd hkl (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans hkl hij) (lt_irrefl _)
  · exact absurd hkl (lt_irrefl _)

/-- Stopped expectation of a finite sum of measurable functions is the sum of stopped expectations. -/
theorem tpp_stopped_sum (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (M A : ℝ) (N : ℕ)
    (t : ℝ) {ι : Type*} (T : Finset ι) (Φ : ι → Config g N → ℝ≥0∞)
    (hS : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z})
    (hflow : Measurable (fun Z : Config g N => liveFlow g s t Z))
    (hΦ : ∀ n ∈ T, Measurable (Φ n)) :
    stoppedExpect g s β a ρ M A N t (fun Z => ∑ n ∈ T, Φ n Z) =
      ∑ n ∈ T, stoppedExpect g s β a ρ M A N t (Φ n) := by
  unfold stoppedExpect
  have hfun : (fun Z => Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
      (fun Z => ∑ n ∈ T, Φ n (liveFlow g s t Z)) Z)
      = fun Z => ∑ n ∈ T, Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
        (fun Z => Φ n (liveFlow g s t Z)) Z := by
    funext Z
    unfold Set.indicator
    split_ifs <;> simp
  rw [hfun, lintegral_finsetSum]
  intro n hn
  exact ((hΦ n hn).comp hflow).indicator hS

theorem tpp_nonempty (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Nonempty (Position g) := by
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := measure_univ (μ := mu g ρ)
  rw [Set.univ_eq_empty_iff.2 h] at h1
  simp at h1

/-- Kernel for the pair weight `|x-y|^{-1}` truncated at `q`. -/
noncomputable def tppW1 (g : Geometry) (N : ℕ) (x y : Position g) : ℝ≥0∞ :=
  ENNReal.ofReal (pairWeight g N 1 x y)

theorem tppW1_meas (g : Geometry) (N : ℕ) : Measurable (Function.uncurry (tppW1 g N)) :=
  ENNReal.measurable_ofReal.comp (pairWeight_meas g N 1)

theorem tpp_S_ennreal (g : Geometry) (N : ℕ) (X : Fin N → Position g) :
    ENNReal.ofReal (Sfun g X) ≤
      1 + ∑ p : Fin N, ∑ r : Fin N, (if p < r then tppW1 g N (X p) (X r) else 0) := by
  have hS := tpp_S_le g N X
  have hnn : ∀ p r : Fin N, 0 ≤ (if p < r then pairWeight g N 1 (X p) (X r) else 0) := by
    intro p r; split_ifs
    · exact pairWeight_nonneg g N 1 _ _
    · exact le_rfl
  calc ENNReal.ofReal (Sfun g X)
      ≤ ENNReal.ofReal (1 + ∑ p : Fin N, ∑ r : Fin N,
          (if p < r then pairWeight g N 1 (X p) (X r) else 0)) := ENNReal.ofReal_le_ofReal hS
    _ = 1 + ∑ p : Fin N, ∑ r : Fin N, ENNReal.ofReal (if p < r then pairWeight g N 1 (X p) (X r) else 0) := by
        rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => hnn p r),
          ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg fun r _ => hnn p r)]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hnn p r)]
    _ = 1 + ∑ p : Fin N, ∑ r : Fin N, (if p < r then tppW1 g N (X p) (X r) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
        unfold tppW1
        split_ifs
        · rfl
        · exact ENNReal.ofReal_zero

theorem tppW0_le_one (g : Geometry) (N : ℕ) (x y : Position g) : tppW0 g N x y ≤ 1 := by
  unfold tppW0; split_ifs <;> simp

theorem tppW1_symm (g : Geometry) (N : ℕ) (x y : Position g) : tppW1 g N x y = tppW1 g N y x := by
  unfold tppW1 pairWeight
  rw [GreenProofs.gf_symm g x.val y.val]

theorem tpp_Pfun_nonneg (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : 0 ≤ Pfun g s β a ρ X := by
  unfold Pfun; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem tpp_le_sum4 (a b c d : ℝ≥0∞) (h : 1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) : 1 ≤ a + b + c + d := by
  rcases h with h | h | h | h
  · exact le_add_right (le_add_right (le_add_right h))
  · exact le_add_right (le_add_right (le_add_left h))
  · exact le_add_right (le_add_left h)
  · exact le_add_left h

theorem tpp_eval (a R x y n : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 ≤ n) :
    ENNReal.ofReal a * (ENNReal.ofReal R * ENNReal.ofReal x * ENNReal.ofReal x +
      (16 * (ENNReal.ofReal R * ENNReal.ofReal x * ENNReal.ofReal y) +
        ENNReal.ofReal n * (ENNReal.ofReal R * ENNReal.ofReal y * ENNReal.ofReal x * ENNReal.ofReal x)))
      = ENNReal.ofReal (a * (R * x * x + (16 * (R * x * y) + n * (R * y * x * x)))) := by
  have hRx : 0 ≤ R * x := mul_nonneg hR hx
  have hRy : 0 ≤ R * y := mul_nonneg hR hy
  have hRxx : 0 ≤ R * x * x := mul_nonneg hRx hx
  have hRyx : 0 ≤ R * y * x := mul_nonneg hRy hx
  have hRyxx : 0 ≤ R * y * x * x := mul_nonneg hRyx hx
  have hRxy : 0 ≤ R * x * y := mul_nonneg hRx hy
  have h16 : 0 ≤ 16 * (R * x * y) := mul_nonneg (by norm_num) hRxy
  have hna : 0 ≤ n * (R * y * x * x) := mul_nonneg hn hRyxx
  have ha' : ENNReal.ofReal (R * x * x) = ENNReal.ofReal R * ENNReal.ofReal x * ENNReal.ofReal x := by
    rw [ENNReal.ofReal_mul hRx, ENNReal.ofReal_mul hR]
  have hb' : ENNReal.ofReal (16 * (R * x * y)) = 16 * (ENNReal.ofReal R * ENNReal.ofReal x * ENNReal.ofReal y) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hRx, ENNReal.ofReal_mul hR, ENNReal.ofReal_ofNat]
  have hc' : ENNReal.ofReal (n * (R * y * x * x)) =
      ENNReal.ofReal n * (ENNReal.ofReal R * ENNReal.ofReal y * ENNReal.ofReal x * ENNReal.ofReal x) := by
    rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul hRyx, ENNReal.ofReal_mul hRy, ENNReal.ofReal_mul hR]
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_add hRxx (add_nonneg h16 hna),
    ENNReal.ofReal_add h16 hna, ha', hb', hc']

/-- The `J`-bound: the integral of `P · S · √2` against two close-pair indicators. -/
theorem tpp_J (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ cJ : ℝ, 0 < cJ ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ i j k l : Fin N, i < j → k < l → ¬(i = k ∧ j = l) →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) *
          (tppW0 g N (X i) (X j) * tppW0 g N (X k) (X l))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (cJ * q N ^ 6) := by
  obtain ⟨R, hR, NR, hRow⟩ := tpp_row g hg s β Cρ a hβ hCρ hrow
  obtain ⟨K0, hK0, hW0⟩ := tppW0_ball g hg Cρ hCρ
  obtain ⟨C1, hC1, hW1⟩ := pairWeight_ball g hg Cρ 1 zero_le_one (by norm_num) hCρ
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Real.sqrt 2 * (R * K0 ^ 2 + 16 * (R * K0 * C1) + R * C1 * K0 ^ 2),
    by positivity, max (max NR 6) 2, ?_⟩
  intro ρ hρ N hN hN2 i j k l hij hkl hne
  have h1 : NR ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h6 : 6 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hqpos : 0 < q N := by unfold q; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  have hqle : q N ≤ 1 := by
    unfold q
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hNq : (N : ℝ) * q N = 1 := by
    unfold q
    have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  obtain ⟨x0⟩ := tpp_nonempty g Cρ ρ hρ
  have hpi : Measure.pi (fun _ : Fin N => mu g ρ) = markLawOn g ρ ∅ (fun _ => x0) := by
    unfold markLawOn; simp
  rw [hpi]
  have hK : Measurable (hKernel g a N) := (hKernel_meas_even g hg a hrow.1 hrow.2.1 N).1
  have hmP : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  have hPR : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ T x ≤ ENNReal.ofReal R :=
    fun T hT x => hRow ρ hρ N h1 hN2 T hT x
  have hB0 : ∀ x, ∫⁻ y, tppW0 g N x y ∂mu g ρ ≤ ENNReal.ofReal (K0 * q N ^ 3) :=
    fun x => hW0 ρ hρ N h6 x
  have hB1 : ∀ x, ∫⁻ y, tppW1 g N x y ∂mu g ρ ≤ ENNReal.ofReal (C1 * q N ^ 3) :=
    fun x => hW1 ρ hρ N hN2 x
  set P : (Fin N → Position g) → ℝ≥0∞ := fun X => ENNReal.ofReal (Pfun g s β a ρ X) with hPdef
  set W0ij : (Fin N → Position g) → ℝ≥0∞ := fun X => tppW0 g N (X i) (X j) with hW0ijdef
  set W0kl : (Fin N → Position g) → ℝ≥0∞ := fun X => tppW0 g N (X k) (X l) with hW0kldef
  set W : (Fin N → Position g) → ℝ≥0∞ := fun X => W0ij X * W0kl X with hWdef
  have hpij : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hpkl : Measurable (fun X : Fin N → Position g => (X k, X l)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply l)
  have hmW0ij : Measurable W0ij :=
    Measurable.comp (g := Function.uncurry (tppW0 g N)) (f := fun X : Fin N → Position g => (X i, X j))
      (tppW0_meas g N) hpij
  have hmW0kl : Measurable W0kl :=
    Measurable.comp (g := Function.uncurry (tppW0 g N)) (f := fun X : Fin N → Position g => (X k, X l))
      (tppW0_meas g N) hpkl
  have hmW : Measurable W := hmW0ij.mul hmW0kl
  have hmE : ∀ p r : Fin N, Measurable (fun X : Fin N → Position g =>
      if p < r then tppW1 g N (X p) (X r) else 0) := by
    intro p r
    by_cases h : p < r
    · simp only [h, if_true]
      exact Measurable.comp (g := Function.uncurry (tppW1 g N))
        (f := fun X : Fin N → Position g => (X p, X r)) (tppW1_meas g N)
        ((measurable_pi_apply p).prodMk (measurable_pi_apply r))
    · simp only [h, if_false]; exact measurable_const
  have hmPE : ∀ p r : Fin N, Measurable (fun X : Fin N → Position g =>
      P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X) := fun p r =>
    (hmP.mul (hmE p r)).mul hmW
  -- pointwise bound
  have hpt : ∀ X : Fin N → Position g,
      ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * W X ≤
        ENNReal.ofReal (Real.sqrt 2) * (P X * W X + ∑ p : Fin N, ∑ r : Fin N,
          P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X) := by
    intro X
    have hPnn := tpp_Pfun_nonneg g s β a ρ X
    have hS := tpp_S_ennreal g N X
    have hS1 : (1:ℝ) ≤ Sfun g X := le_max_left _ _
    have e1 : ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2)
        = ENNReal.ofReal (Real.sqrt 2) * (P X * ENNReal.ofReal (Sfun g X)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hPnn (by linarith)), ENNReal.ofReal_mul hPnn]
      simp only [hPdef]; ring
    rw [e1]
    calc ENNReal.ofReal (Real.sqrt 2) * (P X * ENNReal.ofReal (Sfun g X)) * W X
        ≤ ENNReal.ofReal (Real.sqrt 2) * (P X * (1 + ∑ p : Fin N, ∑ r : Fin N,
            (if p < r then tppW1 g N (X p) (X r) else 0))) * W X := by
          gcongr
      _ = _ := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_mul, mul_one, add_mul, mul_assoc]
  have hPW : Measurable (fun X => P X * W X) := hmP.mul hmW
  obtain ⟨gfun, hgfun⟩ : ∃ gf : Fin N → ℝ≥0∞, gf = fun p => (if p = i then 1 else 0) + (if p = j then 1 else 0)
      + (if p = k then 1 else 0) + (if p = l then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨Kin, hKin⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) *
      ENNReal.ofReal (C1 * q N ^ 3) := ⟨_, rfl⟩
  obtain ⟨Kout, hKout⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal R * ENNReal.ofReal (C1 * q N ^ 3) *
      ENNReal.ofReal (K0 * q N ^ 3) * ENNReal.ofReal (K0 * q N ^ 3) := ⟨_, rfl⟩
  have hgge : ∀ p : Fin N, (p = i ∨ p = j ∨ p = k ∨ p = l) → 1 ≤ gfun p := by
    intro p hp
    rw [hgfun]
    dsimp only
    apply tpp_le_sum4
    rcases hp with h | h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (Or.inl (by simp [h])))
    · exact Or.inr (Or.inr (Or.inr (by simp [h])))
  have hgsum : ∑ p : Fin N, gfun p = 4 := by
    rw [hgfun]
    simp [Finset.sum_add_distrib]
    norm_num
  -- the bound on each `(p,r)` term
  have hpr : ∀ p r : Fin N, ∫⁻ X, P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X
      ∂(markLawOn g ρ ∅ (fun _ => x0)) ≤ Kin * (gfun p * gfun r) + Kout := by
    intro p r
    by_cases hpr : p < r
    swap
    · simp only [hpr, if_false, mul_zero, zero_mul, lintegral_zero]
      exact zero_le
    simp only [hpr, if_true]
    by_cases hA : (p = i ∨ p = j ∨ p = k ∨ p = l) ∧ (r = i ∨ r = j ∨ r = k ∨ r = l)
    · have hgg : 1 ≤ gfun p * gfun r := by
        simpa using mul_le_mul' (hgge p hA.1) (hgge r hA.2)
      have hKle : Kin ≤ Kin * (gfun p * gfun r) := le_mul_of_one_le_right (zero_le) hgg
      by_cases hpk : p = k ∧ r = l
      · have hdrop : ∫⁻ X, P X * tppW1 g N (X p) (X r) * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
            ≤ ∫⁻ X, P X * tppW1 g N (X p) (X r) * W0ij X ∂(markLawOn g ρ ∅ (fun _ => x0)) := by
          refine lintegral_mono fun X => ?_
          simp only [hWdef]
          calc P X * tppW1 g N (X p) (X r) * (W0ij X * W0kl X)
              ≤ P X * tppW1 g N (X p) (X r) * (W0ij X * 1) := by
                gcongr
                exact tppW0_le_one g N _ _
            _ = _ := by ring
        have hne2 : ¬(p = i ∧ r = j) := fun h => hne ⟨h.1.symm.trans hpk.1, h.2.symm.trans hpk.2⟩
        have hT := tpp_two g Cρ ρ hρ P (tppW1 g N) (tppW0 g N) hmP (tppW1_meas g N) (tppW0_meas g N)
          (fun x y => tppW1_symm g N x y) (fun x y => tppW0_symm g N x y)
          (ENNReal.ofReal R) (ENNReal.ofReal (C1 * q N ^ 3)) (ENNReal.ofReal (K0 * q N ^ 3))
          p r i j hpr.ne hij.ne (tpp_sub_ne hpr hij hne2) hPR (fun x => hB1 x) (fun x => hB0 x)
          (fun _ => x0)
        calc ∫⁻ X, P X * tppW1 g N (X p) (X r) * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
            ≤ ∫⁻ X, P X * tppW1 g N (X p) (X r) * W0ij X ∂(markLawOn g ρ ∅ (fun _ => x0)) := hdrop
          _ = ∫⁻ X, P X * W0ij X * tppW1 g N (X p) (X r) ∂(markLawOn g ρ ∅ (fun _ => x0)) :=
              lintegral_congr fun X => by ring
          _ ≤ ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) * ENNReal.ofReal (C1 * q N ^ 3) := hT
          _ = Kin := hKin.symm
          _ ≤ Kin * (gfun p * gfun r) := hKle
          _ ≤ Kin * (gfun p * gfun r) + Kout := le_self_add
      · have hdrop : ∫⁻ X, P X * tppW1 g N (X p) (X r) * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
            ≤ ∫⁻ X, P X * tppW1 g N (X p) (X r) * W0kl X ∂(markLawOn g ρ ∅ (fun _ => x0)) := by
          refine lintegral_mono fun X => ?_
          simp only [hWdef]
          calc P X * tppW1 g N (X p) (X r) * (W0ij X * W0kl X)
              ≤ P X * tppW1 g N (X p) (X r) * (1 * W0kl X) := by
                gcongr
                exact tppW0_le_one g N _ _
            _ = _ := by ring
        have hT := tpp_two g Cρ ρ hρ P (tppW1 g N) (tppW0 g N) hmP (tppW1_meas g N) (tppW0_meas g N)
          (fun x y => tppW1_symm g N x y) (fun x y => tppW0_symm g N x y)
          (ENNReal.ofReal R) (ENNReal.ofReal (C1 * q N ^ 3)) (ENNReal.ofReal (K0 * q N ^ 3))
          p r k l hpr.ne hkl.ne (tpp_sub_ne hpr hkl hpk) hPR (fun x => hB1 x) (fun x => hB0 x)
          (fun _ => x0)
        calc ∫⁻ X, P X * tppW1 g N (X p) (X r) * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
            ≤ ∫⁻ X, P X * tppW1 g N (X p) (X r) * W0kl X ∂(markLawOn g ρ ∅ (fun _ => x0)) := hdrop
          _ = ∫⁻ X, P X * W0kl X * tppW1 g N (X p) (X r) ∂(markLawOn g ρ ∅ (fun _ => x0)) :=
              lintegral_congr fun X => by ring
          _ ≤ ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) * ENNReal.ofReal (C1 * q N ^ 3) := hT
          _ = Kin := hKin.symm
          _ ≤ Kin * (gfun p * gfun r) := hKle
          _ ≤ Kin * (gfun p * gfun r) + Kout := le_self_add
    · have hout := hA
      have hT := tpp_three g Cρ ρ hρ P (tppW1 g N) (tppW0 g N) (tppW0 g N) hmP (tppW1_meas g N)
        (tppW0_meas g N) (tppW0_meas g N) (fun x y => tppW1_symm g N x y) (fun x y => tppW0_symm g N x y)
        (fun x y => tppW0_symm g N x y)
        (ENNReal.ofReal R) (ENNReal.ofReal (C1 * q N ^ 3)) (ENNReal.ofReal (K0 * q N ^ 3))
        (ENNReal.ofReal (K0 * q N ^ 3)) i j k l p r hij.ne hkl.ne hpr.ne (tpp_sub_ne hij hkl hne)
        hout hPR (fun x => hB1 x) (fun x => hB0 x) (fun x => hB0 x) (fun _ => x0)
      calc ∫⁻ X, P X * tppW1 g N (X p) (X r) * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
          = ∫⁻ X, P X * tppW1 g N (X p) (X r) * tppW0 g N (X k) (X l) * tppW0 g N (X i) (X j)
              ∂(markLawOn g ρ ∅ (fun _ => x0)) := by
            refine lintegral_congr fun X => ?_
            simp only [hWdef, hW0ijdef, hW0kldef]
            ring
        _ ≤ ENNReal.ofReal R * ENNReal.ofReal (C1 * q N ^ 3) * ENNReal.ofReal (K0 * q N ^ 3) *
              ENNReal.ofReal (K0 * q N ^ 3) := hT
        _ = Kout := hKout.symm
        _ ≤ Kin * (gfun p * gfun r) + Kout := le_add_left le_rfl
  have hT0 : ∫⁻ X, P X * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
      ≤ ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) * ENNReal.ofReal (K0 * q N ^ 3) := by
    have hT := tpp_two g Cρ ρ hρ P (tppW0 g N) (tppW0 g N) hmP (tppW0_meas g N) (tppW0_meas g N)
      (fun x y => tppW0_symm g N x y) (fun x y => tppW0_symm g N x y)
      (ENNReal.ofReal R) (ENNReal.ofReal (K0 * q N ^ 3)) (ENNReal.ofReal (K0 * q N ^ 3))
      i j k l hij.ne hkl.ne (tpp_sub_ne hij hkl hne) hPR (fun x => hB0 x) (fun x => hB0 x) (fun _ => x0)
    calc ∫⁻ X, P X * W X ∂(markLawOn g ρ ∅ (fun _ => x0))
        = ∫⁻ X, P X * tppW0 g N (X k) (X l) * tppW0 g N (X i) (X j) ∂(markLawOn g ρ ∅ (fun _ => x0)) := by
          refine lintegral_congr fun X => ?_
          simp only [hWdef, hW0ijdef, hW0kldef]
          ring
      _ ≤ _ := hT
  have hsum : ∑ p : Fin N, ∑ r : Fin N, ∫⁻ X, P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X
      ∂(markLawOn g ρ ∅ (fun _ => x0)) ≤ ∑ p : Fin N, ∑ r : Fin N, (Kin * (gfun p * gfun r) + Kout) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => hpr p r
  have hK1 : ∑ p : Fin N, ∑ r : Fin N, Kin * (gfun p * gfun r) = 16 * Kin := by
    have h : ∑ p : Fin N, ∑ r : Fin N, Kin * (gfun p * gfun r)
        = Kin * ((∑ p : Fin N, gfun p) * (∑ r : Fin N, gfun r)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    rw [h, hgsum]; ring
  have hK2 : ∑ p : Fin N, ∑ r : Fin N, Kout = (N : ℝ≥0∞) * N * Kout := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hsumeq : ∑ p : Fin N, ∑ r : Fin N, (Kin * (gfun p * gfun r) + Kout)
      = 16 * Kin + (N : ℝ≥0∞) * N * Kout := by
    simp only [Finset.sum_add_distrib]
    rw [hK1, hK2]
  have hPW : Measurable (fun X => P X * W X) := hmP.mul hmW
  have hbound : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * W X
      ∂(markLawOn g ρ ∅ (fun _ => x0)) ≤
      ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) *
        ENNReal.ofReal (K0 * q N ^ 3) + (16 * Kin + (N : ℝ≥0∞) * N * Kout)) := by
    calc ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * W X
          ∂(markLawOn g ρ ∅ (fun _ => x0))
        ≤ ∫⁻ X, ENNReal.ofReal (Real.sqrt 2) * (P X * W X + ∑ p : Fin N, ∑ r : Fin N,
            P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X)
            ∂(markLawOn g ρ ∅ (fun _ => x0)) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.sqrt 2) * ∫⁻ X, (P X * W X + ∑ p : Fin N, ∑ r : Fin N,
            P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X)
            ∂(markLawOn g ρ ∅ (fun _ => x0)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.sqrt 2) * (∫⁻ X, P X * W X ∂(markLawOn g ρ ∅ (fun _ => x0)) +
            ∑ p : Fin N, ∑ r : Fin N, ∫⁻ X, P X * (if p < r then tppW1 g N (X p) (X r) else 0) * W X
              ∂(markLawOn g ρ ∅ (fun _ => x0))) := by
          congr 1
          rw [lintegral_add_left hPW]
          congr 1
          rw [lintegral_finsetSum _ (fun p _ => Finset.measurable_sum _ (fun r _ => hmPE p r))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [lintegral_finsetSum _ (fun r _ => hmPE p r)]
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) *
            ENNReal.ofReal (K0 * q N ^ 3) + ∑ p : Fin N, ∑ r : Fin N, (Kin * (gfun p * gfun r) + Kout)) :=
          mul_le_mul_of_nonneg_left (add_le_add hT0 hsum) (by positivity)
      _ = ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal R * ENNReal.ofReal (K0 * q N ^ 3) *
            ENNReal.ofReal (K0 * q N ^ 3) + (16 * Kin + (N : ℝ≥0∞) * N * Kout)) := by rw [hsumeq]
  -- numerics
  have hNN : (N : ℝ≥0∞) * N = ENNReal.ofReal ((N : ℝ) * N) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hx0 : 0 ≤ K0 * q N ^ 3 := mul_nonneg hK0.le (pow_nonneg hqpos.le 3)
  have hy0 : 0 ≤ C1 * q N ^ 3 := mul_nonneg hC1.le (pow_nonneg hqpos.le 3)
  have hn0 : (0:ℝ) ≤ (N : ℝ) * N := by positivity
  have hNq3 : (N : ℝ) * N * q N ^ 3 ≤ 1 := by
    have e : (N : ℝ) * N * q N ^ 3 = q N := by
      calc (N : ℝ) * N * q N ^ 3 = ((N : ℝ) * q N) * ((N : ℝ) * q N) * q N := by ring
        _ = q N := by rw [hNq]; ring
    rw [e]; exact hqle
  have hZ : 0 ≤ R * C1 * K0 ^ 2 * q N ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg hR.le hC1.le) (sq_nonneg _)) (pow_nonneg hqpos.le 6)
  have hreal : Real.sqrt 2 * (R * (K0 * q N ^ 3) * (K0 * q N ^ 3) +
      (16 * (R * (K0 * q N ^ 3) * (C1 * q N ^ 3)) +
        (N : ℝ) * N * (R * (C1 * q N ^ 3) * (K0 * q N ^ 3) * (K0 * q N ^ 3))))
      ≤ Real.sqrt 2 * (R * K0 ^ 2 + 16 * (R * K0 * C1) + R * C1 * K0 ^ 2) * q N ^ 6 := by
    have hsplit : Real.sqrt 2 * (R * (K0 * q N ^ 3) * (K0 * q N ^ 3) +
        (16 * (R * (K0 * q N ^ 3) * (C1 * q N ^ 3)) +
          (N : ℝ) * N * (R * (C1 * q N ^ 3) * (K0 * q N ^ 3) * (K0 * q N ^ 3))))
        = Real.sqrt 2 * ((R * K0 ^ 2 + 16 * (R * K0 * C1)) * q N ^ 6 +
          ((N : ℝ) * N * q N ^ 3) * (R * C1 * K0 ^ 2 * q N ^ 6)) := by ring
    have hle : ((N : ℝ) * N * q N ^ 3) * (R * C1 * K0 ^ 2 * q N ^ 6) ≤ R * C1 * K0 ^ 2 * q N ^ 6 :=
      mul_le_of_le_one_left hZ hNq3
    rw [hsplit]
    have : Real.sqrt 2 * (R * K0 ^ 2 + 16 * (R * K0 * C1) + R * C1 * K0 ^ 2) * q N ^ 6
        = Real.sqrt 2 * ((R * K0 ^ 2 + 16 * (R * K0 * C1)) * q N ^ 6 + R * C1 * K0 ^ 2 * q N ^ 6) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hsq.le
  refine hbound.trans ?_
  rw [hNN, hKin, hKout]
  exact (le_of_eq (tpp_eval (Real.sqrt 2) R (K0 * q N ^ 3) (C1 * q N ^ 3) ((N : ℝ) * N)
    hsq.le hR.le hx0 hy0 hn0)).trans (ENNReal.ofReal_le_ofReal hreal)
/-- Indicator kernel of the close-pair gate, times the pair-of-pairs weight. -/
noncomputable def tppYt (g : Geometry) (N : ℕ) (i j k l : Fin N) (X : Fin N → Position g) : ℝ≥0∞ :=
  if i < j ∧ k < l ∧ (i ≠ k ∨ j ≠ l) then tppW0 g N (X i) (X j) * tppW0 g N (X k) (X l) else 0

theorem tppYt_meas (g : Geometry) (N : ℕ) (i j k l : Fin N) : Measurable (tppYt g N i j k l) := by
  unfold tppYt
  split_ifs
  · exact (Measurable.comp (g := Function.uncurry (tppW0 g N)) (f := fun X : Fin N → Position g => (X i, X j))
      (tppW0_meas g N) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).mul
      (Measurable.comp (g := Function.uncurry (tppW0 g N)) (f := fun X : Fin N → Position g => (X k, X l))
      (tppW0_meas g N) ((measurable_pi_apply k).prodMk (measurable_pi_apply l)))
  · exact measurable_const

noncomputable def tppTerm (g : Geometry) (N : ℕ) (p q : Fin N) (m : Fin 3)
    (Yf : (Fin N → Position g) → ℝ≥0∞) (Z : Config g N) : ℝ≥0∞ :=
  ENNReal.ofReal |∑ n, inner ℝ (tppD p q m n) (Z n).2| * Yf (configPos Z)

/-- Summand of the velocity expansion, indexed by `(i,j,k,l,m,b)`; `b` selects the pair `(i,j)` or `(k,l)`. -/
noncomputable def tppPhi (g : Geometry) (N : ℕ) (x : Fin N × Fin N × Fin N × Fin N × Fin 3 × Bool)
    (Z : Config g N) : ℝ≥0∞ :=
  if x.2.2.2.2.2 then
    tppTerm g N x.1 x.2.1 x.2.2.2.2.1 (tppYt g N x.1 x.2.1 x.2.2.1 x.2.2.2.1) Z
  else
    tppTerm g N x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (tppYt g N x.1 x.2.1 x.2.2.1 x.2.2.2.1) Z

theorem tppTerm_meas (g : Geometry) (N : ℕ) (p q : Fin N) (m : Fin 3)
    (Yf : (Fin N → Position g) → ℝ≥0∞) (hYf : Measurable Yf) :
    Measurable (tppTerm g N p q m Yf) := by
  have hX : Measurable (configPos : Config g N → Fin N → Position g) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst
  unfold tppTerm
  refine Measurable.mul ?_ (hYf.comp hX)
  refine ENNReal.measurable_ofReal.comp ?_
  refine (continuous_abs.measurable).comp ?_
  refine Finset.measurable_sum _ fun n _ => ?_
  exact measurable_const.inner (measurable_snd.comp (measurable_pi_apply n))

theorem tppPhi_meas (g : Geometry) (N : ℕ) (x : Fin N × Fin N × Fin N × Fin N × Fin 3 × Bool) :
    Measurable (tppPhi g N x) := by
  unfold tppPhi
  split_ifs
  · exact tppTerm_meas g N _ _ _ _ (tppYt_meas g N _ _ _ _)
  · exact tppTerm_meas g N _ _ _ _ (tppYt_meas g N _ _ _ _)

theorem tpp_pointwise_speed (g : Geometry) (N : ℕ) (Z : Config g N) :
    twoPairSpeed g Z ≤ ∑ x, tppPhi g N x Z := by
  have hnest : ∑ x, tppPhi g N x Z = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m : Fin 3,
      (tppPhi g N (i, j, k, l, m, true) Z + tppPhi g N (i, j, k, l, m, false) Z) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [hnest]
  have hpair : ∀ i j k l : Fin N, i < j → k < l →
      (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Z) i j ≤ 3 * q N ∧
          pairDist g (configPos Z) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Z i).2 - (Z j).2‖ + ‖(Z k).2 - (Z l).2‖) else 0)
      ≤ ∑ m : Fin 3, (tppPhi g N (i, j, k, l, m, true) Z + tppPhi g N (i, j, k, l, m, false) Z) := by
    intro i j k l hij hkl
    by_cases hc : (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Z) i j ≤ 3 * q N ∧
        pairDist g (configPos Z) k l ≤ 3 * q N
    · rw [if_pos hc]
      have h1 : tppW0 g N (configPos Z i) (configPos Z j) = 1 := by
        unfold tppW0; exact if_pos hc.2.1
      have h2 : tppW0 g N (configPos Z k) (configPos Z l) = 1 := by
        unfold tppW0; exact if_pos hc.2.2
      have hY : tppYt g N i j k l (configPos Z) = 1 := by
        unfold tppYt; rw [if_pos ⟨hij, hkl, hc.1⟩, h1, h2, one_mul]
      have hA : ∀ m : Fin 3, |((Z i).2 - (Z j).2) m| = |∑ n, inner ℝ (tppD i j m n) (Z n).2| := by
        intro m
        rw [tpp_inner_tppD i j m (fun n => (Z n).2)]
        simp
      have hB : ∀ m : Fin 3, |((Z k).2 - (Z l).2) m| = |∑ n, inner ℝ (tppD k l m n) (Z n).2| := by
        intro m
        rw [tpp_inner_tppD k l m (fun n => (Z n).2)]
        simp
      have hPa : ∀ m : Fin 3, tppPhi g N (i, j, k, l, m, true) Z
          = ENNReal.ofReal |∑ n, inner ℝ (tppD i j m n) (Z n).2| := by
        intro m
        simp [tppPhi, tppTerm, hY]
      have hPb : ∀ m : Fin 3, tppPhi g N (i, j, k, l, m, false) Z
          = ENNReal.ofReal |∑ n, inner ℝ (tppD k l m n) (Z n).2| := by
        intro m
        simp [tppPhi, tppTerm, hY]
      simp only [hPa, hPb]
      have hsplit : ‖(Z i).2 - (Z j).2‖ + ‖(Z k).2 - (Z l).2‖ ≤
          ∑ m : Fin 3, |((Z i).2 - (Z j).2) m| + ∑ m : Fin 3, |((Z k).2 - (Z l).2) m| :=
        add_le_add (tpp_norm_le _) (tpp_norm_le _)
      simp only [hA, hB] at hsplit ⊢
      calc ENNReal.ofReal (‖(Z i).2 - (Z j).2‖ + ‖(Z k).2 - (Z l).2‖)
          ≤ ENNReal.ofReal (∑ m : Fin 3, |∑ n, inner ℝ (tppD i j m n) (Z n).2| +
              ∑ m : Fin 3, |∑ n, inner ℝ (tppD k l m n) (Z n).2|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            simpa only [hA, hB] using hsplit
        _ = ∑ m : Fin 3, ENNReal.ofReal |∑ n, inner ℝ (tppD i j m n) (Z n).2| +
              ∑ m : Fin 3, ENNReal.ofReal |∑ n, inner ℝ (tppD k l m n) (Z n).2| := by
            rw [ENNReal.ofReal_add (Finset.sum_nonneg fun m _ => abs_nonneg _)
              (Finset.sum_nonneg fun m _ => abs_nonneg _),
              ENNReal.ofReal_sum_of_nonneg fun m _ => abs_nonneg _,
              ENNReal.ofReal_sum_of_nonneg fun m _ => abs_nonneg _]
        _ = ∑ m : Fin 3, (ENNReal.ofReal |∑ n, inner ℝ (tppD i j m n) (Z n).2| +
              ENNReal.ofReal |∑ n, inner ℝ (tppD k l m n) (Z n).2|) := by
            rw [Finset.sum_add_distrib]
    · rw [if_neg hc]
      exact zero_le
  unfold twoPairSpeed
  calc ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, ∑ l ∈ Finset.Ioi k,
          (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Z) i j ≤ 3 * q N ∧
            pairDist g (configPos Z) k l ≤ 3 * q N then
            ENNReal.ofReal (‖(Z i).2 - (Z j).2‖ + ‖(Z k).2 - (Z l).2‖) else 0)
      ≤ ∑ i, ∑ j, ∑ k, ∑ l, ∑ m : Fin 3,
          (tppPhi g N (i, j, k, l, m, true) Z + tppPhi g N (i, j, k, l, m, false) Z) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        refine Finset.sum_le_sum fun k _ => ?_
        refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        exact hpair i j k l (Finset.mem_Ioi.1 hj) (Finset.mem_Ioi.1 hl)
    _ = _ := rfl
/-- Velocity-expansion bound for the two-pair speed (the `hpt` input of `twoPairs_exit_of`). -/
theorem tpp_speed (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (twoPairSpeed g) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^4 * (q N)^6) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Cv, hCv, hV⟩ := ThermalChaos.velocity_integration g hg s β Cρ hβ hCρ
  obtain ⟨N₁, hVN⟩ := hV a ha ha'
  obtain ⟨cJ, hcJ, N₂, hJ⟩ := tpp_J g hg s β Cρ a hβ hCρ hrow
  refine ⟨6 * Cv * cJ, by positivity, max N₁ N₂, ?_⟩
  intro ρ heq N hN hN2 M A hM hA t ht
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hcl := (hVN ρ heq N hN1 hN2 M A hM hA t ht).2
  have hρ := heq.density
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN2 A hA).2.2.2.1 M
  have hS : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    measurableSet_lt measurable_const hτ
  have hflow : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    (FlowProofs.flow_measurable_proof g hg s N hN2).2.1.comp (measurable_const.prodMk measurable_id)
  have key : ∀ (p q' : Fin N) (m : Fin 3) (Y : (Fin N → Position g) → ℝ≥0∞), Measurable Y →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * Y X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (cJ * q N ^ 6) →
      stoppedExpect g s β a ρ M A N t (tppTerm g N p q' m Y) ≤
        ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (cJ * q N ^ 6) := by
    intro p q' m Y hY hJY
    have h := hcl Y (fun _ => tppD p q' m) hY measurable_const
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (lintegral_mono fun X => ?_).trans hJY
    unfold Set.indicator
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ (zero_le)
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum := tpp_sum_sq_tppD p q' m
      have hS1 : (1:ℝ) ≤ Sfun g X := le_max_left _ _
      have hPS : 0 ≤ Pfun g s β a ρ X * Sfun g X := mul_nonneg (tpp_Pfun_nonneg g s β a ρ X) (by linarith)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hPS
    · exact zero_le
  have hphi : ∀ x : Fin N × Fin N × Fin N × Fin N × Fin 3 × Bool,
      stoppedExpect g s β a ρ M A N t (tppPhi g N x) ≤
        ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (cJ * q N ^ 6) := by
    rintro ⟨i, j, k, l, m, b⟩
    have hJY : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * tppYt g N i j k l X
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (cJ * q N ^ 6) := by
      by_cases hg' : i < j ∧ k < l ∧ (i ≠ k ∨ j ≠ l)
      · simp only [tppYt, if_pos hg']
        exact hJ ρ hρ N hN2' hN2 i j k l hg'.1 hg'.2.1
          (fun h => hg'.2.2.elim (fun h' => h' h.1) (fun h' => h' h.2))
      · simp only [tppYt, if_neg hg', mul_zero, lintegral_zero]
        exact zero_le
    cases b
    · exact key k l m (tppYt g N i j k l) (tppYt_meas g N _ _ _ _) hJY
    · exact key i j m (tppYt g N i j k l) (tppYt_meas g N _ _ _ _) hJY
  have hcardR : ((Fintype.card (Fin N × Fin N × Fin N × Fin N × Fin 3 × Bool) : ℕ) : ℝ)
      = (N:ℝ)^4 * 6 := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  calc stoppedExpect g s β a ρ M A N t (twoPairSpeed g)
      ≤ stoppedExpect g s β a ρ M A N t (fun Z => ∑ x, tppPhi g N x Z) := by
        unfold stoppedExpect
        refine lintegral_mono fun Z => ?_
        unfold Set.indicator
        split_ifs
        · exact tpp_pointwise_speed g N _
        · exact zero_le
    _ = ∑ x, stoppedExpect g s β a ρ M A N t (tppPhi g N x) :=
        tpp_stopped_sum g s β a ρ M A N t Finset.univ (tppPhi g N) hS hflow
          (fun x _ => tppPhi_meas g N x)
    _ ≤ ∑ x : Fin N × Fin N × Fin N × Fin N × Fin 3 × Bool,
          ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (cJ * q N ^ 6) :=
        Finset.sum_le_sum fun x _ => hphi x
    _ = ENNReal.ofReal ((6 * Cv * cJ) * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^4 * (q N)^6) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (mul_nonneg hCv.le (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [hcardR]
        ring

/-- `twoPairs_exit` (A9, frozen statement in `Stop/Flux.lean`): proof via `twoPairs_exit_of`,
with `hdet` = `twoPairs_det` and `hpt` = `tpp_speed`. -/
theorem twoPairs_exit_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^4 * (q N)^5) :=
  twoPairs_exit_of g hg s β Cρ a hβ hCρ hrow A hA
    (fun ρ N hN M A T => twoPairs_det g hg s a ρ N hN M A T)
    (tpp_speed g hg s β Cρ a hβ hCρ hrow)

end ThermalChaos.StopProofs

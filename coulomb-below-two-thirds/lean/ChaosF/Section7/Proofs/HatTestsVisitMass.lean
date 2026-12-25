module

public import ChaosF.Section7.Proofs.ArrVisitSums

/-! # Radius-bin to translated visit sums, with incidence on the coarse array -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical MeasureTheory

theorem hat_tests_visit_incidence {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Zh Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S' S : Finset (Fin N)) (κ Λ z U : ℝ) (hs : S ⊆ S')
    (hc : F.Coarse (L.I.from' b) Zh 20 Λ S')
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z y κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Zh 20).Adj i j) :
    let A := (S ×ˢ S).filter fun e =>
      Fine F L b Z y κ z (Icc L.I.b L.T') e.1 e.2 ∧
        spd F L b Z e.1 e.2 ≤ 2*U
    ∀ i, (A.filter fun e => e.1=i ∨ e.2=i).card ≤ 2 * ⌊Λ⌋₊ := by
  intro A i
  let B := A.filter fun e => e.1=i ∨ e.2=i
  by_cases hi : i ∈ S
  · let C := F.ccomp (L.I.from' b) Zh 20 i
    let D := ({i} : Finset (Fin N))
    have hsub : B ⊆ (D ×ˢ C) ∪ (C ×ˢ D) := by
      intro e he
      obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
      obtain ⟨hprod,hfine,_⟩ := Finset.mem_filter.mp he
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hprod
      have ha := hf e.1 h₁ e.2 h₂ hfine
      rcases heq with h | h
      · apply Finset.mem_union_left
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,h ▸ ha.reachable⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h ▸ ha.symm.reachable⟩,Finset.mem_singleton.mpr h⟩
    have hC : C.card ≤ ⌊Λ⌋₊ := Nat.le_floor (hc.comp i (hs hi))
    calc
      B.card ≤ ((D ×ˢ C) ∪ (C ×ˢ D)).card := Finset.card_le_card hsub
      _ ≤ (D ×ˢ C).card + (C ×ˢ D).card := Finset.card_union_le _ _
      _ = 2 * C.card := by simp [D,Finset.card_product,two_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ hC
  · have hB : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
      exact hi (heq.elim (fun h => h ▸ h₁) (fun h => h ▸ h₂))
    change B.card ≤ _
    rw [hB,Finset.card_empty]
    exact Nat.zero_le _

private theorem hat_tests_speed_ratio {u L : ℝ} (hL : 1 ≤ L)
    (hu : 0 < u) (hU : u ≤ 4*L^2) (n : ℕ) (hn : n=1 ∨ n=2) :
    u^4 / (min 1 u)^n ≤ 256*L^8 := by
  by_cases h : u ≤ 1
  · rw [min_eq_right h]
    have hM : (1:ℝ) ≤ 256*L^8 := by
      have := one_le_pow₀ (n := 8) hL
      linarith
    refine le_trans ?_ hM
    rcases hn with rfl | rfl
    · rw [pow_one, div_le_one hu]
      calc u^4 = u * u^3 := by ring
           _ ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.le h) hu.le
           _ = u := mul_one _
    · rw [div_le_one (sq_pos_of_pos hu)]
      calc u^4 = u^2 * u^2 := by ring
           _ ≤ u^2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.le h) (sq_nonneg _)
           _ = u^2 := mul_one _
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), one_pow, div_one]
    exact (pow_le_pow_left₀ hu.le hU 4).trans_eq (by ring)

theorem hat_tests_visit_mass {N : ℕ} (hN : 2≤N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ z A : ℝ) (hz : 0<z) (hA : 0≤A)
    (K : Finset (ℝ × ℝ)) (hK : ∀ p∈K, 0<p.2 ∧ p.2 ≤ 4*logScale N^2)
    (hcover : ∀ i ∈ S, ∀ j ∈ S,
      Fine F L b Z y κ z (Icc L.I.b L.T') i j →
        ∃ p ∈ K, z ≤ p.1 ∧ p.1 ≤ 2*z ∧ p.2 ≤ spd F L b Z i j ∧ spd F L b Z i j ≤ 2*p.2)
    (hcard : ∀ p ∈ K, (((S ×ˢ S).filter fun e =>
      Fine F L b Z y κ p.1 (Icc L.I.b L.T') e.1 e.2 ∧
        spd F L b Z e.1 e.2 ≤ 2*p.2).card : ℝ) ≤ A*((N:ℝ)^2*scTau N*p.1^2*p.2^4)) :
    ∀ n : ℕ, (n=1 ∨ n=2) →
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        (Uw F L b Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j))^n) ≤
      K.card*(1024*logScale N^8*A)*((N:ℝ)^2*scTau N*z^2)*(charge N/z)^n := by
  intro n hn
  have hn₀ : n ≠ 0 := by rcases hn with rfl | rfl <;> decide
  let J := Icc L.I.b L.T'
  let P := S ×ˢ S
  let W (e : Fin N × Fin N) :=
    (Uw F L b Z y κ z J e.1 e.2 / min 1 (spd F L b Z e.1 e.2))^n
  let B (p : ℝ × ℝ) := P.filter fun e =>
    Fine F L b Z y κ p.1 J e.1 e.2 ∧ spd F L b Z e.1 e.2 ≤ 2*p.2
  let K' := K.filter fun p => z ≤ p.1 ∧ p.1 ≤ 2*z
  let c (p : ℝ × ℝ) := (charge N / z / min 1 p.2)^n
  let D := (1024*logScale N^8*A)*((N:ℝ)^2*scTau N*z^2)*(charge N/z)^n
  have hq : 0 ≤ charge N/z := by unfold charge; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hc (p : ℝ × ℝ) (hp : p ∈ K') : 0 ≤ c p := by
    have hu := (hK p (Finset.mem_filter.mp hp).1).1
    exact pow_nonneg (div_nonneg hq (le_min zero_le_one hu.le)) _
  have hpoint (e : Fin N × Fin N) (he : e ∈ P) :
      W e ≤ ∑ p ∈ K', if e ∈ B p then c p else 0 := by
    by_cases hf : Fine F L b Z y κ z J e.1 e.2
    · obtain ⟨hi,hj⟩ := Finset.mem_product.mp he
      obtain ⟨p,hp,hz₁,hz₂,hu₁,hu₂⟩ := hcover e.1 hi e.2 hj hf
      have hp' : p ∈ K' := Finset.mem_filter.mpr ⟨hp,hz₁,hz₂⟩
      obtain ⟨hne,hfast,t,ht,hclose⟩ := hf
      have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hclose) hz
      have hnew : e ∈ B p := Finset.mem_filter.mpr
        ⟨he,⟨hne,hfast,t,ht,hclose.trans (mul_le_mul_of_nonneg_left hz₁ hκ)⟩,hu₂⟩
      calc
        W e ≤ c p := by
          simp only [W,Uw,ite_eq_left (show Fine F L b Z y κ z J e.1 e.2
            from ⟨hne,hfast,t,ht,hclose⟩), c]
          exact pow_le_pow_left₀
            (div_nonneg hq (le_min zero_le_one (norm_nonneg _)))
            (div_le_div_of_nonneg_left hq (lt_min zero_lt_one (hK p hp).1)
              (min_le_min le_rfl hu₁)) _
        _ = (if e ∈ B p then c p else 0) := (ite_eq_left hnew).symm
        _ ≤ _ := Finset.single_le_sum (f := fun q : ℝ × ℝ => if e ∈ B q then c q else 0)
          (fun q hq' => by split_ifs <;> first | exact hc q hq' | exact le_rfl) hp'
    · simp only [W,Uw,ite_eq_right hf,zero_div,zero_pow hn₀]
      exact Finset.sum_nonneg fun p hp => by
        split_ifs
        · exact hc p hp
        · exact le_rfl
  have hbin (p : ℝ × ℝ) (hp : p ∈ K') : (B p).card * c p ≤ D := by
    obtain ⟨hpK,hp₁,hp₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hU⟩ := hK p hpK
    have hrad := pow_le_pow_left₀ (hz.le.trans hp₁) hp₂ 2
    have hr : p.1^2 ≤ 4*z^2 := hrad.trans_eq (by ring)
    have hv := hat_tests_speed_ratio (st_logScale_one hN) hu hU n hn
    calc
      _ ≤ (A*((N:ℝ)^2*scTau N*p.1^2*p.2^4))*c p :=
        mul_le_mul_of_nonneg_right (hcard p hpK) (hc p hp)
      _ = A*((N:ℝ)^2*scTau N*p.1^2)*(p.2^4/(min 1 p.2)^n)*(charge N/z)^n := by
        rw [show c p = _ from div_pow _ _ _]
        ring
      _ ≤ A*((N:ℝ)^2*scTau N*(4*z^2))*(256*logScale N^8)*(charge N/z)^n := by
        gcongr
      _ = D := by dsimp [D]; ring
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, W (i,j) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => pow_nonneg (div_nonneg (by unfold Uw; split_ifs <;> positivity)
          (le_min zero_le_one (norm_nonneg _))) _)
    _ = ∑ e ∈ P, W e := Finset.sum_product .. |>.symm
    _ ≤ ∑ e ∈ P, ∑ p ∈ K', if e ∈ B p then c p else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ p ∈ K', (B p).card * c p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ e ∈ P, if Fine F L b Z y κ p.1 J e.1 e.2 ∧
            spd F L b Z e.1 e.2 ≤ 2*p.2 then c p else 0 := by
          apply Finset.sum_congr rfl
          intro e he
          simp only [B,Finset.mem_filter,he,true_and]
        _ = _ := by rw [← Finset.sum_filter]; simp [B,nsmul_eq_mul]
    _ ≤ ∑ _ ∈ K', D := Finset.sum_le_sum hbin
    _ = K'.card * D := by simp [nsmul_eq_mul]
    _ ≤ K.card * D :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hD
    _ = _ := by dsimp [D]; ring


theorem hat_tests_visit_sums_of_bins {N : ℕ} (hN : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Zh Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S' S : Finset (Fin N)) (κ Λ W C : ℝ) (hΛ : 0 ≤ Λ) (hC : 0<C)
    (hε : 0 < F.E.ε N) (hs : S ⊆ S') (hc : F.Coarse (L.I.from' b) Zh 20 Λ S')
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ Icc (F.E.ε N) (scRho N),
      Fine F L b Z y κ z (Icc L.I.b L.T') i j →
        (F.cgraph (L.I.from' b) Zh 20).Adj i j)
    (hv : ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4*logScale N^2)
    (K : Finset (ℝ × ℝ))
    (hK : ∀ p ∈ K, p.1 ∈ Icc (F.E.ε N) (scRho N) ∧ scBf N/4 ≤ p.2 ∧ p.2 ≤ 4*logScale N^2)
    (hgrid : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ v ∈ Icc (scBf N/2) (4*logScale N^2),
      ∃ p ∈ K, z ≤ p.1 ∧ p.1 ≤ 2*z ∧ p.2 ≤ v ∧ v ≤ 2*p.2)
    (hcard : ∀ p ∈ K,
      let B := (S ×ˢ S).filter fun e =>
        Fine F L b Z y κ p.1 (Icc L.I.b L.T') e.1 e.2 ∧ spd F L b Z e.1 e.2 ≤ 2*p.2
      ∀ D : ℕ, (∀ i, (B.filter fun e => e.1=i ∨ e.2=i).card ≤ D) →
        (B.card:ℝ) ≤ (4*C+2)*((N:ℝ)^2*scTau N*p.1^2*p.2^4)*D)
    (hW : Λ ≤ W) (hW' : K.card*(1024*logScale N^8*((4*C+2)*(2*Λ))) ≤ W) :
    (∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
      Uw F L b Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j) ≤ W * (N * scTau N * z)) ∧
    (∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
      (Uw F L b Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j))^2 ≤ W * scTau N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let A := (4*C+2)*(2*Λ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB p hp := hcard p hp (2*⌊Λ⌋₊)
    (hat_tests_visit_incidence F L b Zh Z y S' S κ Λ p.1 p.2 hs hc
      (fun i hi j hj => hf i hi j hj p.1 (hK p hp).1))
  have hmass (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (n : ℕ) (hn' : n=1 ∨ n=2) :=
    hat_tests_visit_mass hN F L b Z y S κ z A (hε.trans_le hz.1) hA K
      (fun p hp => ⟨(div_pos hb (by norm_num)).trans_le (hK p hp).2.1,(hK p hp).2.2⟩)
      (fun i hi j hj hv' => hgrid z hz _ ⟨hv'.2.1,hv i hi j hj⟩)
      (fun p hp => (hB p hp).trans (by
        push_cast
        have hD := mul_le_mul_of_nonneg_left (Nat.floor_le hΛ) (show (0:ℝ) ≤ 2 by norm_num)
        have hh := mul_le_mul_of_nonneg_left hD
          (show 0 ≤ (4*C+2)*((N:ℝ)^2*scTau N*p.1^2*p.2^4) by positivity)
        exact hh.trans_eq (by dsimp [A]; ring))) n hn'
  constructor
  · intro z hz
    have hz₀ := hε.trans_le hz.1
    simpa only [pow_one] using (hmass z hz 1 (Or.inl rfl)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' (by positivity))
        (show 0 ≤ (charge N/z)^1 by unfold charge; positivity)).trans_eq (by
          unfold charge
          field_simp [hn.ne',hz₀.ne']))
  · intro z hz
    have hz₀ := hε.trans_le hz.1
    exact (hmass z hz 2 (Or.inr rfl)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' (by positivity))
        (sq_nonneg (charge N/z))).trans_eq (by
          unfold charge
          field_simp [hn.ne',hz₀.ne']))


end ChaosF.Proofs

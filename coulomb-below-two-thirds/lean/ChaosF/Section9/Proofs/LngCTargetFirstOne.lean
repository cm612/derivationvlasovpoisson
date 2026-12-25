module

public import ChaosF.Section9.Proofs.LngCTargetOne
public import ChaosF.Section9.Proofs.LngCTargetFirstSlab

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc)
open S9 Set Classical

private theorem lngC_target_first_mesh {N : ℕ} (hN : 2 ≤ N) {z U x v : ℝ}
    (hz : 0 < z) (hU : 0 < U)
    (hs : lngC_slabLen N z U * U = sc (xT - lngC_M1 x) N)
    (hfloor : sc xT N ≤ U) (hx : x ∈ Icc xe xD) (hv : 0 ≤ v ∧ v ≤ 1 / 1000)
    (htop : U ≤ (N : ℝ) ^ (5 : ℝ)) (m : ℕ) (hm : 7 ≤ m) :
    let V := sc v N * U
    let B := sc v N * max (lngC_width N z U) (sc (xT + x) N)
    0 < V ∧ lngC_slabLen N z U ≤ V ∧ B ≤ lngC_slabLen N z U * V ∧
      ∀ y ∈ ({B, V} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ y ∧ y ≤ (N : ℝ) ^ m := by
  intro V B
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hpos (a : ℝ) : 0 < sc a N := Real.rpow_pos_of_pos hp a
  have hle {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := Real.rpow_le_rpow_of_exponent_le hn h
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hscale : 1 ≤ sc v N := Real.one_le_rpow hn hv.1
  have hV : 0 < V := mul_pos (hpos v) hU
  have hUV : U ≤ V := le_mul_of_one_le_left hU.le hscale
  have hslab : lngC_slabLen N z U ≤ sc xT N :=
    (lngC_slabLen_le hN z U).trans (mul_le_of_le_one_left (hpos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hz.le)))
  have hL₁ : lngC_slabLen N z U ≤ 1 :=
    hslab.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [xT, eta]))
  have hB : B ≤ lngC_slabLen N z U * V := by
    have hw := (div_le_iff₀ hU).mp (lngC_width_mesh hN hz hU)
    have hx' : sc (xT + x) N ≤ lngC_slabLen N z U * U := by
      rw [hs]
      apply hle
      have hf := hx.2
      norm_num [lngC_M1, xD, eta] at hf ⊢
      linarith
    calc
      _ ≤ sc v N * (lngC_slabLen N z U * U) :=
        mul_le_mul_of_nonneg_left (max_le hw hx') (hpos _).le
      _ = _ := by unfold V; ring
  have hVtop : V ≤ (N : ℝ) ^ m := by
    calc
      _ ≤ sc v N * sc 5 N := mul_le_mul_of_nonneg_left htop (hpos _).le
      _ = sc (v + 5) N := (Real.rpow_add hp v 5).symm
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply hle
        linarith [hv.2]
  have hBtop : B ≤ (N : ℝ) ^ m :=
    (hB.trans (mul_le_of_le_one_left hV.le hL₁)).trans hVtop
  have hVlow : (N : ℝ) ^ (-(m : ℝ)) ≤ V :=
    (hle (show -(m : ℝ) ≤ xT by norm_num [xT, eta]; linarith)).trans
      (hfloor.trans hUV)
  have hBlow : (N : ℝ) ^ (-(m : ℝ)) ≤ B := by
    have hx' : -(m : ℝ) ≤ xT + x := by
      have he := hx.1
      norm_num [xe, xT, eta] at he ⊢
      linarith
    exact (hle hx').trans ((le_max_right _ _).trans
      (le_mul_of_one_le_left ((hpos _).le.trans (le_max_right _ _)) hscale))
  refine ⟨hV, hslab.trans (hfloor.trans hUV), hB, ?_⟩
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact ⟨hBlow, hBtop⟩
  · exact ⟨hVlow, hVtop⟩

private theorem lngC_target_first_card {N : ℕ} (hN : 2 ≤ N) (D : Block N)
    (hβ : BetaRange D.β) (hk : likelihoodScale N ≤ D.k) {C κ D' x : ℝ} (hC : 0 < C)
    (hκ : 0 < κ ∧ κ ≤ 1 / 1000000000) (hx : D' = sc x N)
    (hlog : (C + 1) * (logScale N + 1) ≤ sc (κ / 1000) N) :
    C * (logScale N * (sc (κ / 1000) N * (D.k * (charge N / D.ε) * sc (lngC_M1 x) N)) /
      (D' / sc (κ / 1000) N) + 1) ≤ sc (-5 * κ) N * D.k := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hD : 0 < sc xD N := Real.rpow_pos_of_pos hp _
  let g := sc (κ / 1000) N
  let B := D.k * (charge N / D.ε)
  have hratio : sc (lngC_M1 x) N / D' = sc lngC_M N / sc xD N := by
    rw [hx]
    unfold sc
    rw [← Real.rpow_sub hp, ← Real.rpow_sub hp]
    congr 1
    unfold lngC_M1 lngC_M
    ring
  have hnorm (u v : ℝ) : logScale N * (g * (B * u)) / (v / g) =
      logScale N * g ^ 2 * B * (u / v) := by
    rw [div_div_eq_mul_div]
    ring
  have hcost := lngC_target_sample_cost hN D hβ hk (D' := sc xD N) hC hκ hD le_rfl hlog
  change C * (logScale N * (g * (B * sc lngC_M N)) / (sc xD N / g) + 1) ≤
    sc (κ / 100) N * (B * sc lngC_M N / sc xD N) at hcost
  change C * (logScale N * (g * (B * sc (lngC_M1 x) N)) / (D' / g) + 1) ≤ _
  rw [hnorm, hratio, ← hnorm]
  refine hcost.trans ?_
  have hk₀ := (Real.rpow_nonneg hp.le _ : 0 ≤ likelihoodScale N).trans hk
  have he : sc (κ / 100) N * (charge N / D.ε) * sc lngC_M N / sc xD N ≤ sc (-5 * κ) N := by
    unfold sc charge S3.Block.ε coreRadius
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
      ← Real.rpow_sub hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    have hβ₁ := hβ.2
    have hκ₁ := hκ.2
    norm_num [lngC_M, eta]
    linarith
  calc
    _ = (sc (κ / 100) N * (charge N / D.ε) * sc lngC_M N / sc xD N) * D.k := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hk₀

theorem lngC_target_first_carrier :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ (D : Block N) (H : Entries N) (P : Pm) (k : ℕ) (τ : Fin k → VisitTest) (ω : Fin k → ℝ)
        (Ω A t B U x : ℝ) (s : Fin N → ℝ),
        (∀ e, 0 ≤ ω e) → ∑ e, ω e ≤ Ω → 0 < A →
        (∀ i, i ∉ D.O → ∀ a ∈ Icc 0 t, ∀ b ∈ Icc a t, b ≤ entry D H i →
          shellB D H U a b i ≤
            ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc a b, lngC_ShellTubeHit P D U i (τ e) u), ω e) →
        ∃ L : Finset (Fin k), (L.card : ℝ) ≤ C * (logScale N * Ω / A + 1) ∧
          ∀ i, lngC_Portion D H (min t (att D H (sc x N) i)) B A U x (s i) i → ∃ e ∈ L,
            ∃ u ∈ Icc (s i) (min t (att D H (sc x N) i)), u ≤ entry D H i ∧ lngC_ShellTubeHit P D U i (τ e) u ∧
              ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ B * sc (xT + x) N := by
  obtain ⟨C, hC, hpick⟩ := lngC_target_sample
  refine ⟨C, hC, ?_⟩
  intro N hN D H P k τ ω Ω A t B U x s hw hΩ hA hcov
  let Q := fun i => lngC_Portion D H (min t (att D H (sc x N) i)) B A U x (s i) i
  let R := fun i e => ∃ u ∈ Icc (s i) (min t (att D H (sc x N) i)),
    u ≤ entry D H i ∧ lngC_ShellTubeHit P D U i (τ e) u ∧
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ B * sc (xT + x) N
  refine hpick N hN k ω Ω A hw hΩ hA Q R ?_
  intro i hi
  obtain ⟨hiO, a, ha, b, hb, he, hs, hmass, htrack⟩ := hi
  refine hmass.le.trans ((hcov i hiO a ⟨ha.1, (le_min_iff.mp ha.2).1⟩ b ⟨hb.1, (le_min_iff.mp hb.2).1⟩ he).trans ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw e)
  intro e he'
  obtain ⟨_, u, hu, hhit⟩ := Finset.mem_filter.mp he'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    u, ⟨hs.trans hu.1, hu.2.trans hb.2⟩, hu.2.trans he, hhit, htrack u hu⟩

theorem lngC_target_first_resize :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (D : Block N) (H : Entries N)
      (P Q : Pm) (m : ℕ) (t z U x V B A R : ℝ) (s : Fin N → ℝ),
      lngC_Tubes Q m D H t z U → 0 < A → m ≤ P.m → 0 < V →
      lngC_slabLen N z U ≤ V → B ≤ lngC_slabLen N z U * V →
      (∀ y ∈ ({B, V} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ y ∧ y ≤ (N : ℝ) ^ P.m) →
      Q.Lv N * U + U ≤ P.Lv N * V → Q.Lv N * lngC_width N z U + R * sc (xT+x) N ≤ B →
      (∀ i, 0 ≤ s i) →
      (∀ i, ∀ u ∈ Icc 0 t, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U) →
      ∃ L : Finset VisitTest,
        (L.card : ℝ) ≤ C * (logScale N *
          (Q.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U)) / A + 1) ∧
        (∀ τ ∈ L, LOk P D τ ∧ τ.len = lngC_slabLen N z U ∧ τ.U = V ∧ τ.B = B) ∧
        ∀ i, lngC_Portion D H (min t (att D H (sc x N) i)) R A U x (s i) i →
          ∃ τ ∈ L, ∃ u ∈ Icc (s i) (min t (att D H (sc x N) i)), Hits P D τ u i := by
  obtain ⟨C, hC, hpick⟩ := lngC_target_first_carrier
  refine ⟨C, hC, ?_⟩
  intro N hN D H P Q m t z U x V B A R s hlist hA hm hV hL hB hpoly hv hb hs he
  obtain ⟨k, τ, ω, hok, hw, hcov⟩ := hlist
  obtain ⟨I, hi, hh⟩ := hpick N hN D H Q k τ ω _ A t R U x s
    (fun e => (hok e).1) hw hA hcov
  let F := fun e => lngC_resize V B (τ e)
  refine ⟨I.image F, (Nat.cast_le.mpr Finset.card_image_le).trans hi, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨lngC_target_lok hN P Q D _ _ _ _ _ _ (hok e).2 hm hV hL hB hpoly,
      (hok e).2.2.2.2.1, rfl, rfl⟩
  · intro i hi'
    obtain ⟨e, heI, u, hu, hue, hhit, hpos⟩ := hh i hi'
    have hb' : (τ e).B + R * sc (xT+x) N ≤ B := by
      rw [(hok e).2.2.2.2.2.2]
      exact hb
    exact ⟨F e, Finset.mem_image_of_mem _ heI, u, hu,
      lngC_target_enlarge P Q D (τ e) U B V _ hv hb' i u hhit hpos
        (he i u ⟨(hs i).trans hu.1, (le_min_iff.mp hu.2).1⟩ hue)⟩

theorem lngC_target_first_one :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (D : Block N) (H : Entries N) (P Q : Pm)
      (m : ℕ) (t z U x D' R : ℝ) (s : Fin N → ℝ),
      BetaRange D.β → likelihoodScale N ≤ D.k → 0 < D' → D' ≤ sc xD N →
      0 < P.κ ∧ P.κ ≤ 1 / 1000000000 → m ≤ P.m → 7 ≤ P.m →
      Q.Lv N = sc (P.κ / 1000) N → Q.Lv N + max R 1 ≤ sc (P.κ / 400) N →
      (C+1) * (logScale N+1) ≤ sc (P.κ / 1000) N →
      x ∈ Icc xe xD → D' = sc x N → 0 < z → sc xT N ≤ U → U ≤ (N : ℝ) ^ (5 : ℝ) →
      sc z N / min 1 U = sc (lngC_M1 x) N →
      lngC_slabLen N z U * U = sc (xT - lngC_M1 x) N →
      lngC_Tubes Q m D H t z U → (∀ i, 0 ≤ s i) →
      (∀ i, ∀ u ∈ Icc 0 t, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U) →
      ∃ L : Finset VisitTest, (L.card : ℝ) ≤ sc (-5 * P.κ) N * D.k ∧
        (∀ τ ∈ L, LOk P D τ ∧ τ.len = lngC_slabLen N z U ∧
          τ.U = sc (P.κ / 400) N * U ∧
          τ.B = sc (P.κ / 400) N * max (lngC_width N z U) (sc (xT + x) N)) ∧
        ∀ i, lngC_Portion D H (min t (att D H (sc x N) i)) R (D' / sc (P.κ/1000) N) U x (s i) i →
          ∃ τ ∈ L, ∃ u ∈ Icc (s i) (min t (att D H (sc x N) i)), Hits P D τ u i := by
  obtain ⟨C, hC, hs⟩ := lngC_target_first_resize
  refine ⟨C, hC, ?_⟩
  intro N hN D H P Q m t z U x D' R s hβ hk hD' _hle hκ hm hm' hQ hbig hlog hx hDx hz hU htop hscale hlen hlist hstart hvel
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp (y : ℝ) : 0 < sc y N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _
  have hU' := (hp _).trans_le hU
  let K := sc (P.κ / 400) N
  have hK : 0 < K := hp _
  have hQ' : 0 < Q.Lv N := hQ.symm ▸ hp _
  have hP : 1 ≤ P.Lv N := Real.one_le_rpow hn (by linarith [hκ.1])
  obtain ⟨hV,hL,hB,hpoly⟩ := lngC_target_first_mesh (v := P.κ / 400) hN hz hU' hlen hU hx
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩ htop P.m hm'
  have hspeed : Q.Lv N * U + U ≤ P.Lv N * (K * U) := by
    have hsum : Q.Lv N + 1 ≤ K := le_trans (by gcongr; exact le_max_right _ _) hbig
    rw [← add_one_mul]
    exact (mul_le_mul_of_nonneg_right hsum hU'.le).trans (le_mul_of_one_le_left hV.le hP)
  let W := max (lngC_width N z U) (sc (xT+x) N)
  have hsize : Q.Lv N * lngC_width N z U + R * sc (xT+x) N ≤ K * W := by
    have hW : 0 < W := (hp _).trans_le (le_max_right _ _)
    calc
      _ ≤ Q.Lv N * W + max R 1 * W :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hQ'.le)
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (hp _).le
            (zero_le_one.trans (le_max_right _ _)))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hbig hW.le
  obtain ⟨L, hc, ht, hh⟩ := hs N hN D H P Q m t z U x (K * U) (K * W)
    (D' / sc (P.κ/1000) N) R s hlist (div_pos hD' (hp _)) hm hV hL hB hpoly
    hspeed hsize hstart hvel
  refine ⟨L, ?_, ht, hh⟩
  rw [hQ, mul_div_assoc (D.k * _) (sc z N), hscale] at hc
  exact hc.trans (lngC_target_first_card hN D hβ hk hC hκ hDx hlog)

end ChaosF.Proofs

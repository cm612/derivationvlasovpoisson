module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAVisitOne
public import ChaosF.Section9.Proofs.LngATuple
public import ChaosF.Section9.Proofs.LngASelection
public import ChaosF.Section9.Proofs.LngASecondaryMass

/-! # One prescribed visit by a secondary label -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_visit_secondary (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C →
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase,
      ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
          (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) →
          ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, LOk P D τ) →
            ((live D.O fun i => Sec D i ∧ ∃ τ ∈ Lst, ∃ u, Hits P D τ u i).card : ℝ) ≤
              cap (N := N) P Lst.card (sc xrho N * (N * ∑ τ ∈ Lst, τ.mean)) := by
  by_cases hpos : 0 < pad ∧ 0 < Cf ∧ 0 < cf
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro P _ _ _ _ f hf
    exact (hpos ⟨hf.pad_pos, hf.C_pos, hf.c_pos⟩).elim
  obtain ⟨hpad, hCf, hcf⟩ := hpos
  obtain ⟨M, hM0, hM⟩ := vp_vel_lint cf hcf
  let Cv := lngA_visit_coeff Cf M
  have hCv : 0 < Cv := (lngA_visit_constant hCf.le hM0).1
  obtain ⟨NH, hNH⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨Cs, hCs, Ns, hNs⟩ := lngA_secondary_mass T pad Cf cf m₀
  obtain ⟨NA, hNA⟩ := lngA_one_absorb (C := Cs * Cv) hκ
  obtain ⟨C₂,hC₂,N₂,hN₂⟩ := lngA_tuple_count (a + 1) (κ / 2) (by linarith) (by linarith) m 2
  obtain ⟨C₃,hC₃,N₃,hN₃⟩ := lngA_tuple_count (a + 1) (κ / 2) (by linarith) (by linarith) m 3
  refine ⟨(C₂ + C₃) * (m₀ + 1 : ℝ), by positivity, NH + NA + Ns + N₂ + N₃, ?_⟩
  intro P _ hPm hPκ hPC f hf φ hφ N hN hN2 t₀ ht
  obtain ⟨hH4, hHsmall, hH1, hHpad, hHg⟩ := hNH N (by omega) hN2
  let K := (N : ℝ) ^ (κ / 20)
  have hK : 1 ≤ K := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hPκ]
  let Γ := lngA_long_grid φ t₀ (sc xT N) N m
  let A (τ : VisitTest) : Set Phase := {z | ∃ u, τ.Hit φ t₀ (K + 1) u z}
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν, hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  let B := lngA_B m₀ N
  let M' := lngA_M φ N t₀
  let W₂ (σ : Finset VisitTest) : Set (Fin 2 → Phase) :=
    {y | (y 0 ∈ ⋃ τ ∈ σ, A τ) ∧ (y 0, y 1) ∈ M'}
  let W₃ (σ : Finset VisitTest) : Set (Fin 3 → Phase) :=
    {y | (y 0 ∈ ⋃ τ ∈ σ, A τ) ∧ (y 0, y 1) ∈ B ∧ (y 1, y 2) ∈ M'}
  have hgrid := lngA_long_grid_card φ t₀ (sc xT N) N m hN2
  obtain ⟨G₂,hG₂,hF₂⟩ := hN₂ N (by omega) hN2 ν hν Γ hgrid W₂
  obtain ⟨G₃,hG₃,hF₃⟩ := hN₃ N (by omega) hN2 ν hν Γ hgrid W₃
  refine ⟨G₂ ∩ G₃, ?_, ?_⟩
  · rw [hprod N]
    exact lngA_inter hN2 hG₂ hG₃
  intro Z hZ D hDφ hDt hDz hsize Lst hL
  have hDflow : ReferenceFlow T pad f D.φ := by rwa [hDφ]
  have hDtime : D.t₀ ∈ Icc 0 T := by rwa [hDt]
  obtain ⟨σ, hσ, hσcard, hσmean, hhit⟩ :=
    lngA_long_grid_mean hf hN2 P D hDflow hDtime hH1 hHpad hHg Lst hL
  have hsub : σ ⊆ Γ := by simpa only [hDφ, hDt, hPm, Γ] using hσ
  let S : Set Phase := ⋃ τ ∈ σ, A τ
  have hlabels : live D.O (fun i => Sec D i ∧ ∃ τ ∈ Lst, ∃ u, Hits P D τ u i) ⊆
      Finset.univ.filter (fun i : Fin N => Z i ∈ S) := by
    intro i hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨_, _, τ, hτ, u, hu⟩ := hi
    obtain ⟨γ, hγ, hγhit⟩ := hhit τ hτ
    have hx := hγhit u (D.γ 0 i) hu
    rw [hDφ, hDt, hPK, hDz] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨γ, hγ, ⟨u, hx⟩⟩⟩
  have heq : S = {z | ∃ τ ∈ σ, ∃ u, τ.Hit φ t₀ (K + 1) u z} := by
    ext z
    simp [S, A]
  have hmσ : 0 ≤ ∑ τ ∈ σ, τ.mean := by
    apply Finset.sum_nonneg
    intro τ hτ
    obtain ⟨hl, hu, _⟩ := lngA_grid_ok_facts hN2 (lngA_long_grid_mem_ok (hsub hτ))
    exact vp_mean_nonneg τ hl hu.le
  have hmL : 0 ≤ ∑ τ ∈ Lst, τ.mean := by linarith
  have hmass : ν S ≤ ENNReal.ofReal (Cv * K ^ 4 * (128 * ∑ τ ∈ Lst, τ.mean)) := by
    rw [heq]
    exact (lngA_visit_grid_mass hf hφ ht hH4 hHsmall hK hM0 hM hN2 σ hsub).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσmean (by positivity)))
  have hmassReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (by positivity)] at hmassReal
  obtain ⟨hp₂,hp₃⟩ := hNs f hf φ hφ N (by omega) hN2 (by linarith) t₀ ht S
  have hρ : 0 ≤ sc xrho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let L := live D.O (fun i => Sec D i ∧ ∃ τ ∈ Lst, ∃ u, Hits P D τ u i)
  let X := sc xrho N * (N * ∑ τ ∈ Lst, τ.mean)
  let Y := (Lst.card : ℝ) + likelihoodScale N / logScale N + (N : ℝ) ^ κ * X
  have hcard : (σ.card : ℝ) ≤ Lst.card := by exact_mod_cast hσcard
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := add_nonneg (add_nonneg (Nat.cast_nonneg _)
    (div_nonneg (by unfold likelihoodScale; positivity) ((vc_L_ge_one hN2).trans' zero_le_one)))
    (by positivity)
  have hscale (p : ℝ) (hp : p ≤ Cs * sc xrho N * (N * (ν S).toReal)) :
      (σ.card : ℝ) + likelihoodScale N / logScale N + (N : ℝ) ^ (κ / 2) * p ≤ Y := by
    refine add_le_add (add_le_add hcard le_rfl) ?_
    calc
      _ ≤ (N : ℝ) ^ (κ / 2) * (Cs * sc xrho N * (N *
          (Cv * K ^ 4 * (128 * ∑ τ ∈ Lst, τ.mean)))) :=
        mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmassReal (by positivity)) (by positivity))) (by positivity)
      _ = ((N : ℝ) ^ (κ / 2) * (Cs * Cv * K ^ 4 * 128)) * X := by unfold X; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNA N (by omega) hN2) hX
  have hmem (i) (hi : i ∈ L) : i ∉ D.O ∧ Sec D i := by
    simp only [L, live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨hi.1,hi.2.1⟩
  have hs (i) (hi : i ∈ L) := hsize i (hmem i hi).1
  have hsec (i) (hi : i ∈ L) := (hmem i hi).2
  have hM' (i j) (h : Meets D (100 * sc (xT + xD) N) (10 * sc xs N) i j) :
      (Z i, Z j) ∈ M' := by
    unfold Meets Block.bar at h
    rw [hDφ, hDt, hDz] at h
    exact h
  have hbound : (L.card : ℝ) ≤ (C₂ * Y + C₃ * Y) * m₀ := by
    refine lngA_two_classes D m₀ L hs hsec
      (fun e => (fun j => Z (e j)) ∈ W₂ σ) (fun e => (fun j => Z (e j)) ∈ W₃ σ)
      _ _ ?_ ?_ ?_ ?_
    · intro F hF hdis
      exact (hF₂ Z hZ.1 σ hsub F hF hdis).trans (mul_le_mul_of_nonneg_left (hscale _ hp₂) hC₂.le)
    · intro F hF hdis
      exact (hF₃ Z hZ.2 σ hsub F hF hdis).trans (mul_le_mul_of_nonneg_left (hscale _ hp₃) hC₃.le)
    · intro e hi hm
      exact ⟨(Finset.mem_filter.mp (hlabels hi)).2, hM' _ _ hm⟩
    intro e hi hg hm
    have hb := lngA_group_box D _ _ (hs _ hi) hg
    rw [hDz] at hb
    exact ⟨(Finset.mem_filter.mp (hlabels hi)).2, hb, hM' _ _ hm⟩
  unfold cap
  rw [hPκ]
  refine hbound.trans ?_
  change _ ≤ P.C * Y
  rw [← add_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (add_nonneg hC₂.le hC₃.le)).trans hPC) hY

end ChaosF.Proofs

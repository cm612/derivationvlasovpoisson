module

public import ChaosF.Section9.Proofs.LngCLateExcept
public import ChaosF.Section9.Proofs.LngCPushCost
public import ChaosF.Section9.Proofs.LngCPushBinTest

/-! Bound late-source matchings by the two tests for tagged predecessors. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

theorem lngC_late_pairs (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m)
    (hc : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N →
      ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N), Ready P D T pad Cf cf f →
        ∀ R ∈ Icc 1 (sc (12/1000) N), ∀ b ∈ Icc xe xD, ∀ A : Finset VisitTest,
        (∀ τ ∈ A, LOk P D τ ∧ τ.B/τ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N) →
        (A.card : ℝ) ≤ sc (-(2*P.κ)) N * (D.k * R) →
        N * sc xT N * sc (xT+xD) N ^ 2 * (∑ τ ∈ A, cost τ) / sc (xT+b-xD) N ^ 3 ≤
          sc (-85/1000) N * R →
        ∀ (J : Finset VisitTest) (Q : Finset Phase),
        (J.card:ℝ) ≤ sc (-(3*P.κ)) N * D.k →
        (∀ τ ∈ J, LOk P D τ ∧ τ.mean ≤ sc (75/1000-1) N) →
        (Q.card:ℝ) ≤ sc (-(2*P.κ)) N * D.k →
        (∀ c ∈ Q, ‖c‖ ≤ (N:ℝ)^P.m) →
        ∀ M, Apart D M →
        (∀ e∈M, ((∃ τ ∈ J, ∃ u, Hits P D τ u e.2) ∨
          (∃ c ∈ Q, ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 e.2) - c‖ ≤ P.Lv N * sc xVd N)) ∧
          lngC_LateVisit P D b A e.1 e.2) →
        (M.card:ℝ) ≤ θ*(D.k*R) := by
  obtain ⟨ε, hε, _, N₁, hcap⟩ := lngC_late_cap P hκ hc (θ/2) (by positivity)
  obtain ⟨N₂, h16⟩ := lp_absorb 16 (1/1000) (by norm_num)
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN₀ hN T pad Cf cf f D hD R hR b hb A hA hAcard hmean J Q hJ hj hQ hQbox M hM hpair
  let k := D.k * R
  let s := sc (-(2*P.κ)) N
  let y := sc (xT+xD) N
  let δ := sc (xT+b-xD) N
  let V := sc xVd N
  let μ := N * sc xT N * y^2 * (∑ τ ∈ A, cost τ) / δ^3
  have hDk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ likelihoodScale N).trans hD.k_low
  have hDk' : D.k ≤ k := le_mul_of_one_le_right hDk hR.1
  have hk : likelihoodScale N ≤ k := hD.k_low.trans hDk'
  have hk₀ : 0 ≤ k := hDk.trans hDk'
  have hs : 0 ≤ s := (dps_sc_pos hN _).le
  have hR₀ : 0 ≤ R := zero_le_one.trans hR.1
  have hN₁ : 1 ≤ N := by omega
  have hm' : (2:ℝ) ≤ P.m := by exact_mod_cast hm
  have hb₁ := hb.1
  have hlow : ∀ w ∈ ({y,δ,V} : Set ℝ), (N:ℝ)^(-(P.m:ℝ)) ≤ w := by
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> apply dps_sc_mono hN₁ <;>
      norm_num [xT, xD, xe, xVd, eta] at hb₁ ⊢ <;> linarith
  have hsep : y ≤ sc (-P.κ) N * δ := by
    change sc (xT+xD) N ≤ sc (-P.κ) N * sc (xT+b-xD) N
    rw [lngC_part_mul hN]
    apply dps_sc_mono hN₁
    norm_num [xD, xe, eta] at hb₁ ⊢
    linarith [hκ.2]
  have hδ : δ ≤ 1 := by
    rw [← show sc 0 N = 1 by simp [sc]]
    exact dps_sc_mono hN₁ (by linarith [hb.2, show xT < 0 by norm_num [xT, eta]])
  have hV : V ≤ 1 := by
    rw [← show sc 0 N = 1 by simp [sc]]
    exact dps_sc_mono hN₁ (by norm_num [xVd, eta])
  have hparts := lngC_late_products hN P hκ (h16 N (by omega))
  have hμ : 0 ≤ μ := by
    unfold μ
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (dps_sc_pos hN _).le) (sq_nonneg _))
      (Finset.sum_nonneg fun τ hτ => (lngC_push_nonneg hN (hA τ hτ).1).2))
      (pow_nonneg (dps_sc_pos hN _).le _)
  let Hit (i : Fin N) := ∃ τ ∈ J, ∃ u, Hits P D τ u i
  let M₁ := M.filter (fun e => Hit e.2)
  let M₂ := M.filter (fun e => ¬ Hit e.2)
  have hA' (τ : VisitTest) (ht : τ ∈ A) :
      LOk P D τ ∧ τ.B/τ.U ≤ (N:ℝ)^(-P.κ)*δ := hA τ ht
  have hLen (C : ℝ) (hC : C ≤ s * D.k) :
      C + A.card ≤ (ε + 2*s)*k := by
    have hh := mul_le_mul_of_nonneg_left hDk' hs
    have hh' := mul_nonneg hε.le hk₀
    linarith [show (A.card:ℝ) ≤ s*k from hAcard]
  have hJ' : (J.card:ℝ) ≤ s * D.k := hJ.trans
    (mul_le_mul_of_nonneg_right (dps_sc_mono hN₁ (by linarith [hκ.1])) hDk)
  have hSmean : ((N:ℝ) * ∑ τ ∈ J, τ.mean) * μ ≤ s*k := by
    calc
      _ ≤ (D.k * sc (75/1000) N) * μ :=
        mul_le_mul_of_nonneg_right (lngC_late_mass hN J hκ.1 hDk hJ hj) hμ
      _ ≤ (D.k * sc (75/1000) N) * (sc (-85/1000) N * R) :=
        mul_le_mul_of_nonneg_left hmean (mul_nonneg hDk (dps_sc_pos hN _).le)
      _ = (sc (75/1000) N * sc (-85/1000) N) * k := by unfold k; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hparts.2.1 hk₀
  have hQmean : ((Q.card:ℝ) * (N * sc xT N^3 * V^6)) * μ ≤ s*k := by
    have hf : 0 ≤ (N:ℝ) * sc xT N^3 * V^6 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (dps_sc_pos hN _).le _))
        (pow_nonneg (dps_sc_pos hN _).le _)
    have hqcard : (Q.card:ℝ) ≤ D.k := hQ.trans (mul_le_of_le_one_left hDk
      (show s ≤ 1 from Real.rpow_le_one_of_one_le_of_nonpos
        (show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast hN₁) (by linarith [hκ.1])))
    calc
      _ ≤ (D.k * (N * sc xT N^3 * V^6)) * μ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqcard hf) hμ
      _ ≤ (D.k * (N * sc xT N^3 * V^6)) * (sc (-85/1000) N * R) :=
        mul_le_mul_of_nonneg_left hmean (mul_nonneg hDk hf)
      _ = ((N * sc xT N^3 * V^6)*sc (-85/1000) N) * k := by unfold k; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hparts.2.2.1 hk₀
  have hM₁ : (M₁.card:ℝ) ≤ (θ/2)*k := by
    have h := hD.lists.source J A y δ
      (fun τ ht => (Finset.mem_union.mp ht).elim (fun hj' => (hj τ hj').1) (fun ha' => (hA τ ha').1))
      (fun x hx => hlow x (by
        simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
        exact hx.imp id Or.inl))
      hsep (fun τ ht => (hA' τ ht).2) hδ M₁
      (lngC_push_apart_mono hM (Finset.filter_subset _ _))
      (fun e he => ⟨(Finset.mem_filter.mp he).2, (hpair e (Finset.mem_filter.mp he).1).2⟩)
    exact h.trans (hcap N (by omega) hN k _ _ hk (hLen _ hJ') hSmean)
  have hM₂ : (M₂.card:ℝ) ≤ (θ/2)*k := by
    have h := hD.lists.centre Q A y δ V hQbox hA' hlow hsep hδ hV M₂
      (lngC_push_apart_mono hM (Finset.filter_subset _ _))
      (fun e he => by
        obtain ⟨hem, hnot⟩ := Finset.mem_filter.mp he
        exact ⟨((hpair e hem).1.resolve_left hnot), (hpair e hem).2⟩)
    exact h.trans (hcap N (by omega) hN k _ _ hk (hLen _ hQ) hQmean)
  have hsplit : M₁.card + M₂.card = M.card := by
    dsimp only [M₁, M₂]
    exact Finset.card_filter_add_card_filter_not (s := M) (fun e => Hit e.2)
  calc
    (M.card:ℝ) = (M₁.card:ℝ) + M₂.card := by exact_mod_cast hsplit.symm
    _ ≤ (θ/2)*k + (θ/2)*k := add_le_add hM₁ hM₂
    _ = _ := by ring

end ChaosF.Proofs

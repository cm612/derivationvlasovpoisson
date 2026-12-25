module

public import ChaosF.Section7.Proofs.HatTestsSparseCore

/-! # The exact translated Tubes.sparse clause -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

set_option maxHeartbeats 800000 in
theorem hat_tests_tube_sparse (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let y := fun i j t => ypos F L false Z i j t +
          if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C*logScale N^m*likelihoodScale N ∧ ∀ S ⊆ Oᶜ,
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (x : Pos) (r u : ℝ),
            scRf N ≤ r → r ≤ scTau N → r/scTau N ≤ u →
            N*scTau N*r^2*min 1 (u^4) ≤ powScale 20000 N →
            ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
              Fine F L false Z y κ z (Icc L.I.b L.T') e.1 e.2 ∧
              ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧ ‖(Z k).1-x‖ ≤ logScale N^3*L.I.h ∧
                ∃ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a Z e.1 k t).1‖ ≤ r ∧
                  ‖(F.rel L.I.a Z e.1 k t).2‖ ≤ u).card:ℝ) ≤
                (C*logScale N^m)*arr_sparse_cost L z r u := by
  obtain ⟨A,hA,m,N₁,hsmall⟩ := hat_tests_tube_small P hP Bs T pad Cf cf κ (a+1) Cl ml hκ (by linarith) χ hχ
  obtain ⟨B,hB,n,N₂,hcore⟩ := hat_tests_sparse_core P hP Bs T pad Cf cf κ (a+1) Cl ml hκ (by linarith) χ hχ
  let M := max m n
  let C := 30*(1+A+B)^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,2*M+2,N₁+N₂,?_⟩
  intro F N L hn h hOut
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn₀ : (0:ℝ) < N := zero_lt_one.trans_le hn₁
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn₁ (by norm_num [eta])
  have hτ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl₀ := zero_le_one.trans hl
  let R := C*l^(2*M+2)
  have hSsum : A*l^m + B*l^n ≤ (A+B)*l^M := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_left _ _)) hA.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right _ _)) hB.le)
  have hR : (A+B)*l^M ≤ R := by
    have hsum : 0 ≤ A+B := (add_pos hA hB).le
    have hc : A+B ≤ C := by unfold C; nlinarith [sq_nonneg (A+B)]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hC.le)
  have hR' : 30*(B*l^n + A*l^m)^2*l^2 ≤ R := by
    have hh : B*l^n + A*l^m ≤ (1+A+B)*l^M := by
      rw [add_comm (B*l^n)]
      exact hSsum.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc
      _ ≤ 30*((1+A+B)*l^M)^2*l^2 := by gcongr
      _ = R := by dsimp [R,C]; rw [pow_add, pow_mul]; ring
  obtain ⟨G,hG,hout,Gh,hGh,hGhp,hcond⟩ :=
    current_offgood_and hp (hsmall F N L (by omega) h hOut) (hcore F N L (by omega) h hOut)
  refine ⟨G,hG,?_,Gh,hGh,hGhp,hcond⟩
  rintro ⟨Zh,ξ⟩ hq
  obtain ⟨⟨O₁,hO₁,hsmall'⟩,O₂,hO₂,hcore'⟩ := hout (Zh,ξ) hq
  refine ⟨O₁ ∪ O₂,?_,?_⟩
  · have hcard : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card:ℝ)+O₂.card := by
      exact_mod_cast Finset.card_union_le O₁ O₂
    refine (hcard.trans (add_le_add hO₁ hO₂)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hSsum.trans hR) (by linarith)
  · intro S hS z hz x r u hr hrt hu hsp
    have hS₁ : S ⊆ O₁ᶜ := fun i hi => Finset.mem_compl.mpr (fun he =>
      Finset.mem_compl.mp (hS hi) (Finset.mem_union_left _ he))
    have hS₂ : S ⊆ O₂ᶜ := fun i hi => Finset.mem_compl.mpr (fun he =>
      Finset.mem_compl.mp (hS hi) (Finset.mem_union_right _ he))
    have hz₀ : 0 < z := (Real.rpow_pos_of_pos hn₀ _ : 0 < F.E.ε N).trans_le hz.1
    have hw : 0 < charge N/z^2 := div_pos (inv_pos.mpr hn₀) (sq_pos_of_pos hz₀)
    have hc := hcore' S hS₂ (A*l^m) (by positivity) z hz x r u hr hrt hu hsp
    refine (hc ?_).trans (mul_le_mul_of_nonneg_right hR'
      (arr_sparse_cost_nonneg L (by rw [hOut.2.1.1]; exact Real.rpow_nonneg hn₀.le _) z r u))
    intro V hV
    have hv := hsmall' S hS₁ z hz V.w r u V.l V.r hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
      hr (hrt.trans hτ) hu
    rw [hat_tests_tube_weights] at hv
    apply (mul_le_mul_iff_of_pos_right hw).mp
    refine hv.trans_eq ?_
    unfold charge
    field_simp [hn₀.ne',hz₀.ne']
    <;> ring

end ChaosF.Proofs

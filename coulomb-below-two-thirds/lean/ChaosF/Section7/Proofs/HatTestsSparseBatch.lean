module

public import ChaosF.Section7.Proofs.HatTestsSparseTail
public import ChaosF.Section7.Proofs.HatTestsBatch
public import ChaosF.Section7.Proofs.ArrSparseMatch

/-! # Common deletion for sparse translated triples over launch balls -/

@[expose] public section
namespace ChaosF.Proofs
open Set S5 S6 S7 MeasureTheory Classical
open scoped ENNReal

def hatSparseAt {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (D : Finset (Fin N)) (K₀ κ K z y u : ℝ) : Prop :=
  let Z := shift Zh ξ
  let Y := fun i j t => ypos F L false Z i j t +
    if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  ∀ x ∈ lightGrid N, ∀ k : ℕ, ∀ M : Fin k → Fin 3 → Fin N,
    Function.Injective (Function.uncurry M) → (∀ e j, M e j ∉ D) →
    (∀ e, ‖(Z (M e 2)).1-x‖ ≤ 2*logScale N^3*L.I.h ∧
      (∃ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a Z (M e 0) (M e 2) t).1‖ ≤ y ∧
        ‖(F.rel L.I.a Z (M e 0) (M e 2) t).2‖ ≤ u) ∧
      hatRowOK F L K₀ Zh (M e 0) (M e 1) ∧ spd F L false Z (M e 0) (M e 1) ≤ 4*logScale N^2 ∧
      Fine F L false Z Y κ z (Icc L.I.b L.T') (M e 0) (M e 1)) →
    (k:ℝ) ≤ K*arr_sparse_cost L z y u

set_option maxHeartbeats 800000 in
theorem hat_tests_sparse_batch (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Bc : ℝ) (mc : ℕ) (hκ : 0 < κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y u : ℝ,
        scRf N ≤ y → y/scTau N ≤ u → u ≤ 16*logScale N^2 →
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧
        ∀ q ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^20*likelihoodScale N ∧
        hatSparseAt F L χ q.1 q.2 D ((250000/gz 2 N)*(Bc*logScale N^mc)) κ (C*logScale N^20) z y u := by
  obtain ⟨C₀,hC₀,N₁,htail⟩ := hat_tests_sparse_tail P hP Bs T pad Cf cf κ Bc mc hκ χ hχ
  let K := max 1 (coarseMassK Cf cf)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,N₂,hbatch⟩ := hat_tests_batch_test a (27*C₀*K) ha (by positivity) 19 45 3
  refine ⟨C,hC,N₁+N₂,?_⟩
  intro F N L hN h Λ hOut z hz y u hRy hyu hu
  let s := L.I.a
  let l := logScale N
  let Ω := Config N × (Fin N → Pos)
  let μ := curJointLaw F N s
  let H := l^3*L.I.h
  let V (x : Pos) := ({w : Phase | ‖w.1-x‖ ≤ 2*H},{w : Phase | ‖w.1-x‖ ≤ 3*H})
  let B := K*(3*H)^3
  let f := (N:ℝ)*L.I.h^3*(N*scTau N*z^2)*(N*scTau N*y^2*min 1 (u^4))
  let Z := fun q : Ω => shift q.1 q.2
  let Y := fun q : Ω => fun i j t => ypos F L false (Z q) i j t +
    if F.mult s (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t
  let Q (q : Ω) (x : Pos) (w : Fin 3 → Fin N) :=
    Z q (w 2) ∈ (V x).1 ∧
    (∃ t ∈ Icc F.α F.θ, ‖(F.rel s (Z q) (w 0) (w 2) t).1‖ ≤ y ∧
      ‖(F.rel s (Z q) (w 0) (w 2) t).2‖ ≤ u) ∧
    hatRowOK F L ((250000/gz 2 N)*(Bc*l^mc)) q.1 (w 0) (w 1) ∧
    spd F L false (Z q) (w 0) (w 1) ≤ 4*l^2 ∧
    Fine F L false (Z q) (Y q) κ z (Icc L.I.b L.T') (w 0) (w 1)
  have hl := st_logScale_one h.two
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hh : 0 ≤ L.I.h := by rw [hOut.2.1.1]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRf : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hf : 0 ≤ f := by unfold f; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hn₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)
  have hRH : scRf N ≤ H := by
    have H' : scRf N ≤ L.I.h := by
      rw [hOut.2.1.1]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    exact H'.trans (le_mul_of_one_le_left hh (one_le_pow₀ hl))
  have hs : s ∈ paddedWindow F.E.T pad := by
    exact ⟨by linarith [h.ok.start,h.mem.1,h.env.data.pad_pos],
      by linarith [h.ok.stop,h.mem.2,h.env.data.pad_pos]⟩
  have hVm (x : Pos) : MeasurableSet (V x).2 ∧
      RepulsiveChaos.markLaw F.E.f s (V x).2 ≤ ENNReal.ofReal B :=
    ⟨measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const,
      (arr_visit_first_mark_ball h.env.data hs x (show 0 ≤ 3*H by positivity)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))⟩
  have hmove (x : Pos) (Zh : Config N) (ξ : Fin N → Pos) (i : Fin N) (hξ : ‖ξ i‖ ≤ 1)
      (hZ : shift Zh ξ i ∈ (V x).1) : Zh i ∈ (V x).2 := by
    change ‖(Zh i).1 - x‖ ≤ 3*H
    change ‖(shift Zh ξ i).1-x‖ ≤ 2*H at hZ
    have he : (Zh i).1-x = ((shift Zh ξ i).1-x)+scRf N • ξ i := by unfold shift; simp; abel
    rw [he]
    have HH := norm_add_le ((shift Zh ξ i).1-x) (scRf N • ξ i)
    rw [norm_smul,Real.norm_of_nonneg hRf] at HH
    exact HH.trans (by nlinarith [mul_le_of_le_one_right hRf hξ])
  have htest (A : Finset Pos) (_ : A ⊆ lightGrid N) (k : ℕ) :
      μ {q | ∃ M : Fin k → Fin 3 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ x ∈ A, Q q x (M e)} ≤
        ENNReal.ofReal (((27*C₀*K)*l^19*(A.card:ℝ)*(1+f))^k/k.factorial) := by
    let J := A.image V
    refine ((measure_mono ?_).trans (htail F N L (by omega) h hOut z hz y u hRy hyu hu J B hB
      (fun g hg => by obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg; exact hVm x)
      (fun g hg => by obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg; exact hmove x) k)).trans ?_
    · rintro q ⟨M,hM,he⟩
      exact ⟨M,hM,fun e => by
        obtain ⟨x,hx,hq⟩ := he e
        exact ⟨V x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hq⟩⟩
    · apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hcard : (J.card:ℝ) ≤ A.card := Nat.cast_le.mpr Finset.card_image_le
      have he : C₀*l^10*(J.card:ℝ)*(N:ℝ)^3*scTau N*z^2*
          (scTau N*y^2*min 1 (u^4))*B = (27*C₀*K)*l^19*(J.card:ℝ)*f := by
        unfold B H f
        ring
      rw [he]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hcard (by positivity))
          (le_add_of_nonneg_left zero_le_one) hf (by positivity)) _
  obtain ⟨G,hG,hG'⟩ := hbatch N (by omega) h.two (1+f) (le_add_of_nonneg_right hf)
    Pos (lightGrid N) (by exact_mod_cast light_grid_card N h.two) Ω μ Q htest
  refine ⟨G,hG,?_⟩
  intro q hq
  obtain ⟨D,hD,hD'⟩ := hG' q hq
  refine ⟨D,hD,?_⟩
  intro x hx k M hM hkeep he
  refine hD' x hx k M hM (fun e => ⟨⟨?_, (he e).2⟩,hkeep e⟩)
  change ‖(shift q.1 q.2 (M e 2)).1 - x‖ ≤ 2*(logScale N^3*L.I.h)
  exact (he e).1.trans_eq (by ring)

end ChaosF.Proofs

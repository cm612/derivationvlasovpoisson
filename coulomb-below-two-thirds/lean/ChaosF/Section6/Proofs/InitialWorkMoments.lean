module
public import ChaosF.Section6.Proofs.InitialShellProduct
public import ChaosF.Section6.Proofs.InitialMixed
public import ChaosF.Section6.Proofs.InitialDyadic
public import ChaosF.Section6.Proofs.CandWeight
public import ChaosF.Section6.Proofs.StagedTerminal

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def initialWork {N n : ℕ} (F : Pred) (s a b : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos) : ℝ :=
  let Z := shift Zh (glue M ξ ω)
  |F.mult s Z (M e).1 (M e).2*F.work s Z (Icc a b) (M e).1 (M e).2|

set_option maxHeartbeats 800000 in
theorem initial_work_moments (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N),
      IsMatching M → (∀ e, F.Cand s Zh A (Icc F.α F.θ) (M e).1 (M e).2) →
      (∀ e, ‖(Zh (M e).1).2‖ ≤ logScale N^2 ∧ ‖(Zh (M e).2).2‖ ≤ logScale N^2) →
      ∀ (a b : ℝ), s ≤ a → a ≤ b → b ≤ F.θ → ∀ ξ : Fin N → Pos, ∀ S : Finset (Fin n),
      ∫⁻ ω, ∏ e ∈ S, ENNReal.ofReal (initialWork F s a b Zh M ξ e ω) ∂(Measure.pi (F.pairLaw s Zh M)) ≤
        ∏ e ∈ S, ENNReal.ofReal (C*logScale N^2*F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2) := by
  obtain ⟨D,hD,N₁,hprobe⟩ := probe_product_proof P hP Bs T pad Cf cf A 1 hA one_pos
  obtain ⟨L,hL,N₂,hweight⟩ := cand_weight_proof P hP Bs T pad Cf cf A hA
  obtain ⟨N₃,hsc⟩ := cap_scales Cf
  obtain ⟨N₄,hsmall⟩ := nc_small_scales Cf
  let K := 16*max 1 Cf*(2+max 0 (Bs 0))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨4*K*D*L,by positivity,max (max N₁ N₂) (max N₃ N₄),?_⟩
  intro F N s hN h Zh n M hM hCand hspeed a b ha hab hb ξ S
  have hp : F.P.Ok := h.prof ▸ hP
  obtain ⟨he,hρ,hR,hτ,hb₀,heρ,hρR,hs,hspace⟩ := hsc N (by omega) F.E.β h.env.beta
  obtain ⟨hexp,h8⟩ := hsmall N (by omega)
  obtain ⟨k,hk,hz,hdom⟩ := inverse_square_by_visits (F.E.ε N) (scRho N) he heρ
  let z := fun j : ℕ => min (scRho N) (F.E.ε N*2^j)
  let Ls := range (k+1)
  have hzpos (j : ℕ) : 0 < z j := lt_min hρ (mul_pos he (by positivity))
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hzrange (j : ℕ) : z j ≤ scRho N := min_le_left _ _
  let w := fun e => ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖
  have hw (e : Fin n) : 0 < w e := (half_pos hb₀).trans_le (hCand e).2.1
  have hK' : 0 ≤ 16*Cf*(2+max 0 (Bs 0)) := by have := h.env.data.C_pos; positivity
  have hKle : 16*Cf*(2+max 0 (Bs 0)) ≤ K := by unfold K; gcongr; exact le_max_right _ _
  let f := fun e j (ω : Fin n → Pos × Pos) => ENNReal.ofReal
    (frozenShell F s a b (z j) (w e) K (M e).1 (M e).2 (shift Zh (glue M ξ ω)))
  let r := fun (_e : Fin n) j => ENNReal.ofReal (K*D*charge N/(scRf N)^2*z j)
  have hf (e : Fin n) (j : ℕ) : Measurable (f e j) :=
    ((frozen_shell_measurable F s a b (z j) (w e) K (M e).1 (M e).2 P Bs T pad Cf cf h ha hb).comp
      (probe_glue_shift_meas Zh M ξ)).ennreal_ofReal
  have hpoint (e : Fin n) (ω : Fin n → Pos × Pos) :
      ENNReal.ofReal (initialWork F s a b Zh M ξ e ω) ≤ ∑ j ∈ Ls, f e j ω := by
    have hdom' := frozen_work_domination F s a b Zh (glue M ξ ω) P Bs T pad Cf cf h hp
      (M e).1 (M e).2 hexp h8 hs hspace hρR he heρ (probe_glue_unit M ξ ω) (hCand e).2.1 ha hb Ls z hdom
    have hKmon (j : ℕ) : frozenShell F s a b (z j) (w e) (16*Cf*(2+max 0 (Bs 0))) (M e).1 (M e).2 (shift Zh (glue M ξ ω)) ≤
        frozenShell F s a b (z j) (w e) K (M e).1 (M e).2 (shift Zh (glue M ξ ω)) := by
      unfold frozenShell
      split_ifs
      · gcongr <;> try exact hq <;> try exact measureReal_nonneg
      · rfl
    exact (ENNReal.ofReal_le_ofReal (hdom'.trans (sum_le_sum fun j _ => hKmon j))).trans_eq
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => frozen_shell_nonneg F s a b (z j) (w e) K (M e).1 (M e).2 _ (norm_nonneg _) hK.le))
  have hm (p : ∀ e ∈ S, ℕ) (hmem : ∀ e he, p e he ∈ Ls) :
      ∫⁻ ω, ∏ e ∈ S.attach, f e.val (p e.val e.property) ω ∂(Measure.pi (F.pairLaw s Zh M)) ≤
        ∏ e ∈ S.attach, r e.val (p e.val e.property) := by
    let j := fun e => if h : e∈S then p e h else 0
    have hj (e : Fin n) : j e ≤ k := by
      unfold j
      split_ifs with hh
      · have := hmem e hh
        exact Nat.lt_succ_iff.mp (mem_range.mp this)
      · omega
    have hzr (e : Fin n) : z (j e) ∈ Icc (F.E.ε N) (scRho N) := ⟨(hz _ (hj e)).1,hzrange _⟩
    have hpr := hprobe F N s (by omega) h Zh n M hM (fun e => (hCand e).2.1) (fun e => z (j e)) hzr ξ S
    have hpr' : ∫⁻ ω, ∏ e ∈ S, ENNReal.ofReal (w e / z (j e)) *
        volume {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh (glue M ξ ω)) (M e).1 (M e).2 t).1‖ ≤ z (j e)}
        ∂(Measure.pi (F.pairLaw s Zh M)) ≤ ∏ e ∈ S, ENNReal.ofReal (D*(z (j e)/scRf N)^2) := by
      simp only [one_mul] at hpr
      refine hpr.trans_eq ?_
      apply Finset.prod_congr rfl
      intro e _
      rw [if_pos (hCand e).2.2]
    have hsp := initial_shell_product F s a b Zh M ξ P Bs T pad Cf cf h ha hb K D hK.le hD.le
      (fun e => z (j e)) (fun e => hzpos _) hw S hpr'
    calc
      _ = ∫⁻ ω, ∏ e ∈ S, f e (j e) ω ∂(Measure.pi (F.pairLaw s Zh M)) := by
        apply lintegral_congr
        intro ω
        rw [←prod_attach S (fun e => f e (j e) ω)]
        apply prod_congr rfl
        intro e _
        have he := e.property
        simp only [j,dif_pos he]
      _ ≤ ∏ e ∈ S, r e (j e) := hsp
      _ = _ := by
        rw [←prod_attach]
        apply prod_congr rfl
        intro e _
        have he := e.property
        simp only [j,dif_pos he]
  have hsum := initial_mixed_sum (Measure.pi (F.pairLaw s Zh M)) S Ls f r hf hm
  calc
    _ ≤ ∫⁻ ω, ∏ e ∈ S, ∑ j ∈ Ls, f e j ω ∂(Measure.pi (F.pairLaw s Zh M)) :=
      lintegral_mono fun ω => Finset.prod_le_prod' (fun e _ => hpoint e ω)
    _ ≤ _ := hsum
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro e he'
      have hq : 0 ≤ charge N := by unfold charge; positivity
      have hcoef : 0 ≤ K*D*charge N/(scRf N)^2 := by positivity
      have hsz := initial_dyadic_sum (F.E.ε N) (scRho N) he k ((hz k le_rfl).2.trans (hzrange k))
      have hJ := hweight F N s (by omega) h Zh (M e).1 (M e).2 (hCand e) (hspeed e).1 (hspeed e).2
      unfold r
      rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hcoef (hzpos j).le),←Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ K*D*charge N/(scRf N)^2*(4*scRho N) := mul_le_mul_of_nonneg_left hsz hcoef
        _ = 4*K*D*jStar N := by unfold jStar; ring
        _ ≤ 4*K*D*(L*logScale N^2*F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2) := mul_le_mul_of_nonneg_left hJ (by positivity)
        _ = _ := by ring
end ChaosF.Proofs

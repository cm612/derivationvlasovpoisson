module

public import ChaosF.Section3.WorkUnif
public import RepulsiveChaos.Infra.ProfileCut

/-! # Part F, work estimates: the profile of `eq:core` as a profile family of Part D (prefix `wk_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF RepulsiveChaos MeasureTheory Set
open scoped ContDiff

theorem wk_cutoffData {ζ : ℝ → ℝ} (h : Cutoff ζ) : CutoffData ζ :=
  ⟨h.smooth, h.mem_Icc, h.one_of_le, h.zero_of_ge⟩

theorem wk_sigma : 0 < sigmaStar ∧ sigmaStar = 1 / 1000000 := by
  unfold sigmaStar eta; norm_num

theorem wk_coreProfile (ζ : ℝ → ℝ) (r : ℝ) : coreProfile ζ r = cutG ζ sigmaStar r := rfl

/-- The family of Part D built from one cut-off for each `N`. -/
@[instance_reducible] noncomputable def wk_family (Cz : ℝ) (ζ : ℕ → ℝ → ℝ) (h : ∀ ν, Cutoff (ζ ν) ∧ CutoffBound Cz (ζ ν)) : ProfileFamily :=
  cutFamily ζ (fun ν => wk_cutoffData (h ν).1) Cz (fun ν r hr => (h ν).2 1 (by norm_num) r hr)

theorem wk_family_g (Cz : ℝ) (ζ : ℕ → ℝ → ℝ) (h : ∀ ν, Cutoff (ζ ν) ∧ CutoffBound Cz (ζ ν)) (ν : ℕ) (σ : ℝ) :
    (wk_family Cz ζ h).g ν σ = cutG (ζ ν) σ := rfl

/-- `K_ε(x) = ε^-2 g(|x|/ε) x/|x|`. -/
theorem wk_coreForce_of_ne {ζ : ℝ → ℝ} {ε : ℝ} {x : Pos} (hx : x ≠ 0) :
    coreForce ζ ε x = (ε ^ (-2 : ℝ) * cutG ζ sigmaStar (‖x‖ / ε)) • (‖x‖⁻¹ • x) := by
  unfold coreForce
  rw [if_neg hx, wk_coreProfile]

theorem wk_coreForce_continuousAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    ContinuousAt (coreForce ζ ε) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * cutG ζ sigmaStar (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x := by
    have hg : ContinuousAt (cutG ζ sigmaStar) (‖x‖ / ε) :=
      (cutG_continuousOn (wk_cutoffData hζ) sigmaStar).continuousAt (Ioi_mem_nhds (div_pos hn hε))
    have hr : ContinuousAt (fun y : Pos => ‖y‖ / ε) x := (continuous_norm.div_const ε).continuousAt
    have hi : ContinuousAt (fun y : Pos => ‖y‖⁻¹) x := continuous_norm.continuousAt.inv₀ hn.ne'
    exact (continuousAt_const.mul (hg.comp (x := x) (f := fun y : Pos => ‖y‖ / ε) hr)).smul (hi.smul continuousAt_id)
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (wk_coreForce_of_ne hy).symm

theorem wk_logScale_one_le {N : ℕ} (hN : 2 ≤ N) : 1 ≤ ChaosF.logScale N := by
  have h4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  show 1 ≤ Real.log (2 * (N : ℝ))
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h4

/-- Uniformity in the cut-off by a diagonal argument: an estimate which holds, with constants depending on the sequence, for every sequence of admissible
objects (one for each `N`) holds with constants which do not depend on the object. -/
theorem wk_diagonal {ι : Type*} (adm : ι → Prop) (Q : ℝ → ℕ → ι → ℕ → Prop)
    (hmono : ∀ C C' m m' z N, 0 < C → C ≤ C' → m ≤ m' → 2 ≤ N → adm z → Q C m z N → Q C' m' z N)
    (h : ∀ z : ℕ → ι, (∀ ν, adm (z ν)) → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N, N₀ ≤ N → 2 ≤ N → Q C m (z N) N) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ z, adm z → ∀ N, N₀ ≤ N → 2 ≤ N → Q C m z N := by
  classical
  by_contra hcon
  have hbad : ∀ j M : ℕ, ∃ z : ι, adm z ∧ ∃ N, M ≤ N ∧ 2 ≤ N ∧ ¬ Q (j + 1) j z N := by
    intro j M
    by_contra hb
    apply hcon
    refine ⟨j + 1, by positivity, j, M, fun z hz N hN h2 => ?_⟩
    by_contra hq
    exact hb ⟨z, hz, N, hN, h2, hq⟩
  choose z hz N hMN h2N hQ using hbad
  -- strictly increasing particle numbers
  let M : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i Mi => max (i + 1) (N i Mi + 1)) j
  let n : ℕ → ℕ := fun j => N j (M j)
  have hMsucc : ∀ j, M (j + 1) = max (j + 1) (N j (M j) + 1) := fun j => rfl
  have hn : StrictMono n := by
    refine strictMono_nat_of_lt_succ (fun j => ?_)
    have h1 : n j + 1 ≤ M (j + 1) := by rw [hMsucc]; exact le_max_right _ _
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (h1.trans (hMN (j + 1) (M (j + 1))))
  let y : ℕ → ι := fun ν => if hν : ∃ j, n j = ν then z hν.choose (M hν.choose) else z 0 0
  have hy : ∀ ν, adm (y ν) := by
    intro ν
    simp only [y]
    split_ifs with hν
    · exact hz _ _
    · exact hz _ _
  have hyn : ∀ j, y (n j) = z j (M j) := by
    intro j
    have hex : ∃ i, n i = n j := ⟨j, rfl⟩
    have hc : hex.choose = j := hn.injective hex.choose_spec
    simp only [y, dif_pos hex]
    rw [hc]
  obtain ⟨C, hC, m, N₀, hgood⟩ := h y hy
  obtain ⟨j, hj⟩ := exists_nat_ge (max C (max (m : ℝ) (N₀ : ℝ)))
  have hjC : C ≤ (j : ℝ) + 1 := by linarith [le_max_left C (max (m : ℝ) (N₀ : ℝ))]
  have hjm : m ≤ j := by
    exact_mod_cast ((le_max_left (m : ℝ) N₀).trans (le_max_right _ _)).trans hj
  have hjN : N₀ ≤ j := by
    exact_mod_cast ((le_max_right (m : ℝ) N₀).trans (le_max_right _ _)).trans hj
  have hnj : N₀ ≤ n j := hjN.trans (hn.id_le j)
  have hq := hgood (n j) hnj (h2N j (M j))
  rw [hyn j] at hq
  exact hQ j (M j) (hmono _ _ _ _ _ _ hC hjC hjm (h2N j (M j)) (hz j (M j)) hq)

end ChaosF.Proofs

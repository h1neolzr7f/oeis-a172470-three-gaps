import OMAStatements.S_oeis_a172470
import Mathlib

namespace OMA.Proof_a172470

open OMA.S_oeis_a172470

private noncomputable def h (n : ℕ) (x : ℝ) : ℝ :=
  (2 * Real.pi * (n : ℝ) + Real.pi / 2 - x) /
    (Real.cos x * Real.exp ((2 * Real.pi * (n : ℝ) + Real.pi / 2 - x) * Real.tan x))

private lemma cos_two_pi_nat_add (n : ℕ) (t : ℝ) :
    Real.cos (2 * Real.pi * (n : ℝ) + t) = Real.cos t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) + t = (2 * Real.pi * (n : ℝ) + t) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.cos_add_two_pi, ih]

private lemma sin_two_pi_nat_add (n : ℕ) (t : ℝ) :
    Real.sin (2 * Real.pi * (n : ℝ) + t) = Real.sin t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) + t = (2 * Real.pi * (n : ℝ) + t) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add_two_pi, ih]

private lemma exp_nat_ge_pow (m : ℕ) : Real.exp 1 ^ m ≤ Real.exp (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ, Real.exp_add]
    exact mul_le_mul_of_nonneg_right ih (Real.exp_pos 1).le

private lemma eq_target_iff_h {n : ℕ} {x u : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    ((u : ℂ) + (((2 * Real.pi * (n : ℝ) + Real.pi / 2 - x) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((u : ℂ) + (((2 * Real.pi * (n : ℝ) + Real.pi / 2 - x) : ℝ) : ℂ) * Complex.I) =
      (-(Real.log 2) / 2 : ℂ) ↔
      u = -((2 * Real.pi * (n : ℝ) + Real.pi / 2 - x) * Real.tan x) ∧ h n x = Real.log 2 / 2 := by
  set v : ℝ := 2 * Real.pi * (n : ℝ) + Real.pi / 2 - x
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
  have hcosv : Real.cos v = Real.sin x := by
    have hv : v = 2 * Real.pi * (n : ℝ) + (Real.pi / 2 - x) := by ring
    rw [hv, cos_two_pi_nat_add, Real.cos_pi_div_two_sub]
  have hsinv : Real.sin v = Real.cos x := by
    have hv : v = 2 * Real.pi * (n : ℝ) + (Real.pi / 2 - x) := by ring
    rw [hv, sin_two_pi_nat_add, Real.sin_pi_div_two_sub]
  have hexp :
      Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        ((Real.exp u * Real.sin x : ℝ) : ℂ) + ((Real.exp u * Real.cos x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add_mul_I]
    simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcosv, hsinv]
    push_cast
    ring
  rw [hexp, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_re,
    Complex.neg_re, Complex.div_ofNat_im, Complex.neg_im]
  simp only [mul_zero, sub_zero, add_zero, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : Real.exp u * (u * Real.cos x + v * Real.sin x) = 0 := by linarith
    rcases mul_eq_zero.mp h2' with hexp0 | hu0
    · exact absurd hexp0 (Real.exp_pos u).ne'
    · have hu : u = -(v * Real.tan x) := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_pos.ne']
        linarith
      refine ⟨hu, ?_⟩
      have h1' : Real.exp u * (u * Real.sin x - v * Real.cos x) = -(Real.log 2) / 2 := by linarith
      rw [hu] at h1'
      have htrig : -(v * Real.tan x) * Real.sin x - v * Real.cos x = -(v / Real.cos x) := by
        rw [Real.tan_eq_sin_div_cos]
        have hsc := Real.sin_sq_add_cos_sq x
        calc -(v * (Real.sin x / Real.cos x)) * Real.sin x - v * Real.cos x
            = -(v * (Real.sin x ^ 2 + Real.cos x ^ 2)) / Real.cos x := by
              field_simp [hcos_pos.ne']; ring
          _ = -(v / Real.cos x) := by rw [hsc]; ring
      rw [htrig, Real.exp_neg] at h1'
      unfold h
      change v / (Real.cos x * Real.exp (v * Real.tan x)) = Real.log 2 / 2
      have hexp_pos : 0 < Real.exp (v * Real.tan x) := Real.exp_pos _
      field_simp [hcos_pos.ne', hexp_pos.ne'] at h1' ⊢
      linarith
  · rintro ⟨hu, hh⟩
    unfold h at hh
    change v / (Real.cos x * Real.exp (v * Real.tan x)) = Real.log 2 / 2 at hh
    subst hu
    have hexp_pos : 0 < Real.exp (v * Real.tan x) := Real.exp_pos _
    have htrig : -(v * Real.tan x) * Real.sin x - v * Real.cos x = -(v / Real.cos x) := by
      rw [Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq x
      calc -(v * (Real.sin x / Real.cos x)) * Real.sin x - v * Real.cos x
          = -(v * (Real.sin x ^ 2 + Real.cos x ^ 2)) / Real.cos x := by
            field_simp [hcos_pos.ne']; ring
        _ = -(v / Real.cos x) := by rw [hsc]; ring
    have htrig2 : -(v * Real.tan x) * Real.cos x + v * Real.sin x = 0 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_pos.ne']
      ring
    constructor
    · have : Real.exp (-(v * Real.tan x)) * (-(v * Real.tan x) * Real.sin x - v * Real.cos x) =
          -(v / (Real.cos x * Real.exp (v * Real.tan x))) := by
        rw [htrig, Real.exp_neg]
        field_simp [hcos_pos.ne', hexp_pos.ne']
      linarith
    · have : Real.exp (-(v * Real.tan x)) * (-(v * Real.tan x) * Real.cos x + v * Real.sin x) = 0 := by
        rw [htrig2, mul_zero]
      linarith

private lemma h_continuousOn (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi / 2) :
    ContinuousOn (h n) (Set.Icc a b) := by
  unfold h
  refine ContinuousOn.div ?_ ?_ ?_
  · exact continuousOn_const.sub continuousOn_id
  · refine ContinuousOn.mul Real.continuous_cos.continuousOn ?_
    refine ContinuousOn.rexp (ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_)
    exact Real.continuousOn_tan.mono fun x hx => by
      have : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], lt_of_le_of_lt hx.2 hb⟩).ne'
      exact this
  · intro x hx
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], lt_of_le_of_lt hx.2 hb⟩
    exact (mul_pos hcos_pos (Real.exp_pos _)).ne'

private lemma h_lo_gt {n : ℕ} (hn : 1 ≤ n) :
    Real.log 2 / 2 < h n (1 / (16 * (n : ℝ))) := by
  set x : ℝ := 1 / (16 * (n : ℝ))
  set v : ℝ := 2 * Real.pi * (n : ℝ) + Real.pi / 2 - x
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 16 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hx_lt_pi2 : x < Real.pi / 2 := by linarith
  have hcos_ge : 511 / 512 ≤ Real.cos x := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := x)
    have hxsq : x ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    linarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hsin_nonneg : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith)
  have hv_gt : 2 * Real.pi * (n : ℝ) < v := by
    unfold v; linarith
  have hv_le : v ≤ (5 * Real.pi / 2) * (n : ℝ) := by
    unfold v
    nlinarith
  have hv_tan_lt : v * Real.tan x < 1 := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 : v * Real.sin x ≤ (5 * Real.pi / 2) * (n : ℝ) * x := by
      exact mul_le_mul hv_le hsin_le hsin_nonneg (by positivity)
    have hnx : (n : ℝ) * x = 1 / 16 := by
      unfold x; field_simp [show (n : ℝ) ≠ 0 by linarith]
    have h2 : (5 * Real.pi / 2) * ((n : ℝ) * x) < 511 / 512 := by
      rw [hnx]; linarith
    have h3 : v * Real.sin x < Real.cos x := by linarith
    rw [mul_div_assoc', div_lt_one hcos_pos]
    exact h3
  have hexp_lt : Real.exp (v * Real.tan x) < 2.72 := by
    have h1 : Real.exp (v * Real.tan x) < Real.exp 1 := Real.exp_lt_exp.mpr hv_tan_lt
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have hv_ge : 6.28 < v := by nlinarith
  have hden_le : Real.cos x * Real.exp (v * Real.tan x) < 2.72 := by
    have hexp_pos : 0 < Real.exp (v * Real.tan x) := Real.exp_pos _
    nlinarith
  have hden_pos : 0 < Real.cos x * Real.exp (v * Real.tan x) :=
    mul_pos hcos_pos (Real.exp_pos _)
  unfold h
  change Real.log 2 / 2 < v / (Real.cos x * Real.exp (v * Real.tan x))
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [lt_div_iff₀ hden_pos]
  nlinarith

private lemma h_lt_of_ge {n0 m n : ℕ} {x_hi x : ℝ}
    (hn0 : 1 ≤ n0) (hn : n0 ≤ n)
    (hx_hi_pos : 0 < x_hi) (hx_hi_le : x_hi ≤ x) (hx_lt : x < Real.pi / 2)
    (hc_ge_one : 1 ≤ 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6))
    (hm_le : (m : ℝ) ≤ 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6))
    (hmain_bound : (2 * Real.pi * (n0 : ℝ) + Real.pi / 2) / (Real.exp 1 ^ m) < Real.log 2 / 2) :
    h n x < Real.log 2 / 2 := by
  set c0 : ℝ := 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6)
  set r : ℝ := (n : ℝ) / (n0 : ℝ)
  set v : ℝ := 2 * Real.pi * (n : ℝ) + Real.pi / 2 - x
  have hn0_pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast hn0
  have hr_ge : 1 ≤ r := by
    unfold r
    rw [le_div_iff₀ hn0_pos, one_mul]
    exact_mod_cast hn
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt⟩
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsin_gt : x_hi - x_hi ^ 3 / 6 < Real.sin x_hi := Real.sin_gt_sub_cube hx_hi_pos
  have hsin_le : Real.sin x_hi ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx_lt.le hx_hi_le
  have hsin_gt_x : x_hi - x_hi ^ 3 / 6 < Real.sin x := lt_of_lt_of_le hsin_gt hsin_le
  have hsin_nonneg : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hv_gt : 2 * Real.pi * (n : ℝ) < v := by unfold v; linarith
  have hv_lt : v < 2 * Real.pi * (n : ℝ) + Real.pi / 2 := by unfold v; linarith
  have htan_arg_ge : r * c0 / Real.cos x ≤ v * Real.tan x := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_le_div_iff_of_pos_right hcos_pos]
    have hrc : r * c0 = 2 * Real.pi * (n : ℝ) * (x_hi - x_hi ^ 3 / 6) := by
      unfold r c0; field_simp [hn0_pos.ne']
    rw [hrc]
    have h1 : 2 * Real.pi * (n : ℝ) * (x_hi - x_hi ^ 3 / 6) ≤ 2 * Real.pi * (n : ℝ) * Real.sin x := by
      exact mul_le_mul_of_nonneg_left hsin_gt_x.le (by positivity)
    have h2 : 2 * Real.pi * (n : ℝ) * Real.sin x ≤ v * Real.sin x := by
      exact mul_le_mul_of_nonneg_right hv_gt.le hsin_nonneg
    exact h1.trans h2
  have hrc_split : r * c0 / Real.cos x = c0 + c0 * (r / Real.cos x - 1) := by ring
  have hrcos_ge : 1 ≤ r / Real.cos x := by
    rw [le_div_iff₀ hcos_pos]; linarith
  have hexp_tail : r / Real.cos x ≤ Real.exp (c0 * (r / Real.cos x - 1)) := by
    have h1 : r / Real.cos x ≤ c0 * (r / Real.cos x - 1) + 1 := by
      nlinarith
    exact h1.trans (Real.add_one_le_exp _)
  have hexp_ge : r * Real.exp c0 ≤ Real.cos x * Real.exp (v * Real.tan x) := by
    have h1 : Real.exp (r * c0 / Real.cos x) ≤ Real.exp (v * Real.tan x) :=
      Real.exp_le_exp.mpr htan_arg_ge
    rw [hrc_split, Real.exp_add] at h1
    have h2 : Real.exp c0 * (r / Real.cos x) ≤ Real.exp c0 * Real.exp (c0 * (r / Real.cos x - 1)) :=
      mul_le_mul_of_nonneg_left hexp_tail (Real.exp_pos _).le
    have h3 : Real.exp c0 * (r / Real.cos x) ≤ Real.exp (v * Real.tan x) := h2.trans h1
    have h4 := mul_le_mul_of_nonneg_left h3 hcos_pos.le
    have heq : Real.cos x * (Real.exp c0 * (r / Real.cos x)) = r * Real.exp c0 := by
      field_simp [hcos_pos.ne']
    linarith
  have hv_r_bound : v < (2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r := by
    have heq : 2 * Real.pi * (n : ℝ) = 2 * Real.pi * (n0 : ℝ) * r := by
      unfold r; field_simp [hn0_pos.ne']
    have hpi2 : Real.pi / 2 ≤ (Real.pi / 2) * r := by
      nlinarith [Real.pi_pos]
    nlinarith
  have hexp_m : Real.exp 1 ^ m ≤ Real.exp c0 :=
    (exp_nat_ge_pow m).trans (Real.exp_le_exp.mpr hm_le)
  have hr_exp_pos : 0 < r * Real.exp c0 := mul_pos (by positivity) (Real.exp_pos _)
  have hden_pos : 0 < Real.cos x * Real.exp (v * Real.tan x) := mul_pos hcos_pos (Real.exp_pos _)
  have h_step1 : h n x < ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) / (r * Real.exp c0) := by
    unfold h
    change v / (Real.cos x * Real.exp (v * Real.tan x)) <
      ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) / (r * Real.exp c0)
    rw [div_lt_div_iff₀ hden_pos hr_exp_pos]
    have hnum_lt : v * (r * Real.exp c0) < ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) * (r * Real.exp c0) :=
      mul_lt_mul_of_pos_right hv_r_bound hr_exp_pos
    have hden_le2 : ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) * (r * Real.exp c0) ≤
        ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) * (Real.cos x * Real.exp (v * Real.tan x)) :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    exact lt_of_lt_of_le hnum_lt hden_le2
  have h_step2 : ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) / (r * Real.exp c0) ≤
      (2 * Real.pi * (n0 : ℝ) + Real.pi / 2) / Real.exp 1 ^ m := by
    have heq : ((2 * Real.pi * (n0 : ℝ) + Real.pi / 2) * r) / (r * Real.exp c0) =
        (2 * Real.pi * (n0 : ℝ) + Real.pi / 2) / Real.exp c0 := by
      field_simp [show r ≠ 0 by linarith]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (Real.exp_pos 1) m) hexp_m
  exact lt_of_lt_of_le h_step1 (h_step2.trans hmain_bound.le)

private lemma branch_exists_and_upper {n : ℕ} (hn : 1 ≤ n) :
    let S := {v : ℝ | 2 * Real.pi * (n : ℝ) < v ∧
      v < 2 * Real.pi * (n : ℝ) + Real.pi / 2 ∧
      ∃ u : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) = (-(Real.log 2) / 2 : ℂ)}
    S.Nonempty ∧ BddBelow S ∧ branchImag n < 2 * Real.pi * (n : ℝ) + Real.pi / 2 := by
  intro S
  have hbdd : BddBelow S := ⟨2 * Real.pi * (n : ℝ), fun v hv => hv.1.le⟩
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := 1 / (16 * (n : ℝ))
  set b : ℝ := 4 / 5
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    unfold a b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hb_lt : b < Real.pi / 2 := by unfold b; linarith
  have hcont : ContinuousOn (h n) (Set.Icc a b) := h_continuousOn n ha_pos hb_lt
  have hfa : Real.log 2 / 2 < h n a := h_lo_gt hn
  have hfb : h n b < Real.log 2 / 2 := by
    refine h_lt_of_ge (n0 := 1) (m := 4) (x_hi := b) le_rfl hn (by unfold b; norm_num) le_rfl hb_lt ?_ ?_ ?_
    · unfold b; push_cast; nlinarith
    · unfold b; push_cast; nlinarith
    · have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
      have hexp4 : (54.59 : ℝ) < Real.exp 1 ^ 4 := by
        have h2 : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith
  have hivt : Real.log 2 / 2 ∈ h n '' Set.Icc a b :=
    intermediate_value_Icc' hab hcont ⟨hfb.le, hfa.le⟩
  rcases hivt with ⟨x, hxmem, hxeq⟩
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hxmem.1
  have hx_lt : x < Real.pi / 2 := lt_of_le_of_lt hxmem.2 hb_lt
  set v : ℝ := 2 * Real.pi * (n : ℝ) + Real.pi / 2 - x
  have hv_mem : v ∈ S := by
    refine ⟨by unfold v; linarith, by unfold v; linarith, ?_⟩
    refine ⟨-(v * Real.tan x), ?_⟩
    exact (eq_target_iff_h hx_pos hx_lt).mpr ⟨rfl, hxeq⟩
  refine ⟨⟨v, hv_mem⟩, hbdd, ?_⟩
  have hinf_le : branchImag n ≤ v := csInf_le hbdd hv_mem
  have hv_lt : v < 2 * Real.pi * (n : ℝ) + Real.pi / 2 := by unfold v; linarith
  exact lt_of_le_of_lt hinf_le hv_lt

private lemma branch_ge_of_bound {n0 m n : ℕ} {x_hi : ℝ}
    (hn0 : 1 ≤ n0) (hn : n0 ≤ n)
    (hx_hi_pos : 0 < x_hi) (_hx_hi_lt : x_hi < Real.pi / 2)
    (hc_ge_one : 1 ≤ 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6))
    (hm_le : (m : ℝ) ≤ 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6))
    (hmain_bound : (2 * Real.pi * (n0 : ℝ) + Real.pi / 2) / (Real.exp 1 ^ m) < Real.log 2 / 2) :
    2 * Real.pi * (n : ℝ) + Real.pi / 2 - x_hi ≤ branchImag n := by
  have hn1 : 1 ≤ n := le_trans hn0 hn
  obtain ⟨hne, _, _⟩ := branch_exists_and_upper hn1
  apply le_csInf hne
  intro v hv
  set x : ℝ := 2 * Real.pi * (n : ℝ) + Real.pi / 2 - v
  have hx_pos : 0 < x := by unfold x; linarith [hv.2.1]
  have hx_lt : x < Real.pi / 2 := by unfold x; linarith [hv.1]
  rcases hv.2.2 with ⟨u, hu⟩
  have hv_eq : v = 2 * Real.pi * (n : ℝ) + Real.pi / 2 - x := by unfold x; ring
  rw [hv_eq] at hu
  have hh : h n x = Real.log 2 / 2 := ((eq_target_iff_h hx_pos hx_lt).mp hu).2
  by_contra hlt
  push Not at hlt
  have hx_ge : x_hi ≤ x := by unfold x; linarith
  have hbad := h_lt_of_ge hn0 hn hx_hi_pos hx_ge hx_lt hc_ge_one hm_le hmain_bound
  linarith

private noncomputable def W (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) / Real.log 2 - 2 - (branchImag n / (2 * Real.pi * Real.log 2) + 1 / 2)

private lemma W_gt_inf {n : ℕ} (hn : 1 ≤ n) :
    7 / (4 * Real.log 2) - 5 / 2 < W n := by
  obtain ⟨_, _, hup⟩ := branch_exists_and_upper hn
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv : branchImag n / (2 * Real.pi * Real.log 2) <
      (2 * Real.pi * (n : ℝ) + Real.pi / 2) / (2 * Real.pi * Real.log 2) :=
    div_lt_div_of_pos_right hup (by positivity)
  have heq : ((n : ℝ) + 2) / Real.log 2 - 2 -
      ((2 * Real.pi * (n : ℝ) + Real.pi / 2) / (2 * Real.pi * Real.log 2) + 1 / 2) =
      7 / (4 * Real.log 2) - 5 / 2 := by
    field_simp [hpi_pos.ne', hlog2_pos.ne']
    ring
  unfold W
  linarith

private lemma W_gt_const {n : ℕ} (hn : 1 ≤ n) : (0.024716 : ℝ) < W n := by
  have hW := W_gt_inf hn
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h7 : (0.024716 : ℝ) + 5 / 2 < 7 / (4 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

private lemma W_lt_of_bound {n0 m n : ℕ} {x_hi W_up : ℝ}
    (hn0 : 1 ≤ n0) (hn : n0 ≤ n)
    (hx_hi_pos : 0 < x_hi) (hx_hi_lt : x_hi < Real.pi / 2)
    (hc_ge_one : 1 ≤ 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6))
    (hm_le : (m : ℝ) ≤ 2 * Real.pi * (n0 : ℝ) * (x_hi - x_hi ^ 3 / 6))
    (hmain_bound : (2 * Real.pi * (n0 : ℝ) + Real.pi / 2) / (Real.exp 1 ^ m) < Real.log 2 / 2)
    (hW_bound : 7 / (4 * Real.log 2) - 5 / 2 + x_hi / (2 * Real.pi * Real.log 2) < W_up) :
    W n < W_up := by
  have hlo := branch_ge_of_bound hn0 hn hx_hi_pos hx_hi_lt hc_ge_one hm_le hmain_bound
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv : (2 * Real.pi * (n : ℝ) + Real.pi / 2 - x_hi) / (2 * Real.pi * Real.log 2) ≤
      branchImag n / (2 * Real.pi * Real.log 2) :=
    div_le_div_of_nonneg_right hlo (by positivity)
  have heq : ((n : ℝ) + 2) / Real.log 2 - 2 -
      ((2 * Real.pi * (n : ℝ) + Real.pi / 2 - x_hi) / (2 * Real.pi * Real.log 2) + 1 / 2) =
      7 / (4 * Real.log 2) - 5 / 2 + x_hi / (2 * Real.pi * Real.log 2) := by
    field_simp [hpi_pos.ne', hlog2_pos.ne']
    ring
  unfold W
  linarith

private lemma W_bound_1 {n : ℕ} (hn : 1 ≤ n) : W n < (209 / 1000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  have hexp1 := Real.exp_one_gt_d9
  refine W_lt_of_bound (n0 := 1) (m := 4) (x_hi := 4 / 5) le_rfl hn (by norm_num) (by linarith) ?_ ?_ ?_ ?_
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have hexp4 : (54.59 : ℝ) < Real.exp 1 ^ 4 := by
      have := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 4 ≠ 0)
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith
  · have h1 : 7 / (4 * Real.log 2) < 7 / (4 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (4 / 5 : ℝ) / (2 * Real.pi * Real.log 2) < (4 / 5) / (2 * 3.141592 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

private lemma W_bound_5 {n : ℕ} (hn : 5 ≤ n) : W n < (71 / 1000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlog2_lo := Real.log_two_gt_d9
  have hexp1 := Real.exp_one_gt_d9
  refine W_lt_of_bound (n0 := 5) (m := 6) (x_hi := 1 / 5) (by norm_num) hn (by norm_num) (by linarith) ?_ ?_ ?_ ?_
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have hexp6 : (403 : ℝ) < Real.exp 1 ^ 6 := by
      have := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 6 ≠ 0)
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith
  · have h1 : 7 / (4 * Real.log 2) < 7 / (4 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (1 / 5 : ℝ) / (2 * Real.pi * Real.log 2) < (1 / 5) / (2 * 3.141592 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

private lemma W_bound_23 {n : ℕ} (hn : 23 ≤ n) : W n < (39 / 1000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlog2_lo := Real.log_two_gt_d9
  have hexp1 := Real.exp_one_gt_d9
  refine W_lt_of_bound (n0 := 23) (m := 8) (x_hi := 6 / 100) (by norm_num) hn (by norm_num) (by linarith) ?_ ?_ ?_ ?_
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have hexp8 : (2980 : ℝ) < Real.exp 1 ^ 8 := by
      have := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 8 ≠ 0)
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith
  · have h1 : 7 / (4 * Real.log 2) < 7 / (4 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (6 / 100 : ℝ) / (2 * Real.pi * Real.log 2) < (6 / 100) / (2 * 3.141592 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

private lemma W_bound_41 {n : ℕ} (hn : 41 ≤ n) : W n < (34 / 1000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlog2_lo := Real.log_two_gt_d9
  have hexp1 := Real.exp_one_gt_d9
  refine W_lt_of_bound (n0 := 41) (m := 10) (x_hi := 4 / 100) (by norm_num) hn (by norm_num) (by linarith) ?_ ?_ ?_ ?_
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have hexp10 : (22026 : ℝ) < Real.exp 1 ^ 10 := by
      have := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 10 ≠ 0)
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith
  · have h1 : 7 / (4 * Real.log 2) < 7 / (4 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (4 / 100 : ℝ) / (2 * Real.pi * Real.log 2) < (4 / 100) / (2 * 3.141592 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

private lemma W_bound_50 {n : ℕ} (hn : 50 ≤ n) : W n < (308 / 10000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlog2_lo := Real.log_two_gt_d9
  have hexp1 := Real.exp_one_gt_d9
  refine W_lt_of_bound (n0 := 50) (m := 8) (x_hi := 26 / 1000) (by norm_num) hn (by norm_num) (by linarith) ?_ ?_ ?_ ?_
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have hexp8 : (2980 : ℝ) < Real.exp 1 ^ 8 := by
      have := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 8 ≠ 0)
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith
  · have h1 : 7 / (4 * Real.log 2) < 7 / (4 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (26 / 1000 : ℝ) / (2 * Real.pi * Real.log 2) < (26 / 1000) / (2 * 3.141592 * 0.6931471803) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

private lemma qualifying_iff_fract {n : ℕ} (hn : 1 ≤ n) :
    qualifyingIndex n ↔ Int.fract (((n : ℝ) + 2) / Real.log 2) < W n := by
  set y : ℝ := ((n : ℝ) + 2) / Real.log 2
  have hW_pos : 0 < W n := lt_trans (by norm_num) (W_gt_const hn)
  have hW_lt1 : W n < 1 := lt_trans (W_bound_1 hn) (by norm_num)
  have hb_eq : branchImag n / (2 * Real.pi * Real.log 2) + 1 / 2 = (y - W n) - (2 : ℤ) := by
    unfold W y; push_cast; ring
  have hfl : (⌊y⌋ : ℤ) - 2 - ⌊branchImag n / (2 * Real.pi * Real.log 2) + 1 / 2⌋ =
      ⌊y⌋ - ⌊y - W n⌋ := by
    rw [hb_eq, Int.floor_sub_intCast]
    ring
  rw [qualifyingIndex]
  change (1 ≤ n ∧ (⌊y⌋ : ℤ) - 2 - ⌊branchImag n / (2 * Real.pi * Real.log 2) + 1 / 2⌋ = 1) ↔
    Int.fract y < W n
  rw [hfl, and_iff_right hn]
  have hy_sub : (⌊y⌋ : ℝ) - 1 < y - W n := by
    have := Int.floor_le y
    linarith
  have hy_lt : y - W n < y := by linarith
  have hfl_ge : ⌊y⌋ - 1 ≤ ⌊y - W n⌋ := by
    exact Int.le_floor.mpr (by push_cast; linarith [Int.floor_le y])
  have hfl_le : ⌊y - W n⌋ ≤ ⌊y⌋ := Int.floor_mono hy_lt.le
  constructor
  · intro h1
    have hfl_eq : ⌊y - W n⌋ = ⌊y⌋ - 1 := by omega
    have hlt_fl : y - W n < (⌊y⌋ : ℝ) := by
      have := Int.lt_floor_add_one (y - W n)
      rw [hfl_eq] at this
      push_cast at this
      linarith
    rw [Int.fract]
    linarith
  · intro hfr
    rw [Int.fract] at hfr
    have hlt_fl : y - W n < (⌊y⌋ : ℝ) := by linarith
    have hfl_lt : ⌊y - W n⌋ < ⌊y⌋ := Int.floor_lt.mpr hlt_fl
    omega

private def wNum (m : ℕ) : ℕ :=
  if m < 5 then 209 else if m < 23 then 71 else if m < 41 then 39 else 34

private lemma not_qualifying_small_check :
    ∀ m ∈ Finset.Icc 1 49,
      let z := ((m + 2) * 10 ^ 10) / 6931471808
      (1000 * z + wNum m) * 6931471808 ≤ (m + 2) * 10 ^ 13 ∧
      (m + 2) * 10 ^ 10 < (z + 1) * 6931471803 := by
  decide

private lemma not_qualifying_small {m : ℕ} (hm1 : 1 ≤ m) (hm49 : m ≤ 49) :
    ¬ qualifyingIndex m := by
  have hchk := not_qualifying_small_check m (Finset.mem_Icc.mpr ⟨hm1, hm49⟩)
  dsimp only at hchk
  set z : ℕ := ((m + 2) * 10 ^ 10) / 6931471808
  have h1R : ((z : ℝ) + (wNum m : ℝ) / 1000) * 0.6931471808 ≤ (m : ℝ) + 2 := by
    have hnat : ((1000 * z + wNum m) * 6931471808 : ℝ) ≤ ((m + 2) * 10 ^ 13 : ℝ) := by
      exact_mod_cast hchk.1
    linarith
  have h2R : (m : ℝ) + 2 < ((z : ℝ) + 1) * 0.6931471803 := by
    have hnat : ((m + 2) * 10 ^ 10 : ℝ) < ((z + 1) * 6931471803 : ℝ) := by
      exact_mod_cast hchk.2
    linarith
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hy_lo : (z : ℝ) + (wNum m : ℝ) / 1000 < ((m : ℝ) + 2) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have hw_pos : 0 < (wNum m : ℝ) / 1000 := by
      unfold wNum; split_ifs <;> norm_num
    have hpos : 0 < (z : ℝ) + (wNum m : ℝ) / 1000 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hw_pos
    have hmul : ((z : ℝ) + (wNum m : ℝ) / 1000) * Real.log 2 <
        ((z : ℝ) + (wNum m : ℝ) / 1000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hlog2_hi hpos
    linarith
  have hy_hi : ((m : ℝ) + 2) / Real.log 2 < (z : ℝ) + 1 := by
    rw [div_lt_iff₀ hlog2_pos]
    have hz_pos : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have hmul : ((z : ℝ) + 1) * 0.6931471803 < ((z : ℝ) + 1) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_lo hz_pos
    linarith
  have hfl : ⌊((m : ℝ) + 2) / Real.log 2⌋ = (z : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have : (0 : ℝ) ≤ (wNum m : ℝ) / 1000 := by positivity
      exact_mod_cast (by linarith : (z : ℝ) ≤ ((m : ℝ) + 2) / Real.log 2)
    · exact_mod_cast hy_hi
  have hW_lt : W m < (wNum m : ℝ) / 1000 := by
    unfold wNum
    split_ifs with h5 h23 h41
    · push_cast; exact W_bound_1 hm1
    · push_cast; exact W_bound_5 (by omega)
    · push_cast; exact W_bound_23 (by omega)
    · push_cast; exact W_bound_41 (by omega)
  have hfr_ge : W m < Int.fract (((m : ℝ) + 2) / Real.log 2) := by
    rw [Int.fract, hfl]
    push_cast
    linarith
  rw [qualifying_iff_fract hm1]
  linarith

private lemma qualifying_50 : qualifyingIndex 50 := by
  rw [qualifying_iff_fract (by norm_num)]
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hy_ge : (75 : ℝ) ≤ ((50 : ℕ) + 2 : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]; push_cast; nlinarith
  have hy_lt : ((50 : ℕ) + 2 : ℝ) / Real.log 2 < (75 : ℝ) + 0.02015 := by
    rw [div_lt_iff₀ hlog2_pos]; push_cast; nlinarith
  have hfl : ⌊((50 : ℕ) + 2 : ℝ) / Real.log 2⌋ = (75 : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hy_ge, by push_cast; linarith⟩
  have hfr : Int.fract (((50 : ℕ) + 2 : ℝ) / Real.log 2) < 0.02015 := by
    rw [Int.fract, hfl]; push_cast; linarith
  have hW := W_gt_const (n := 50) (by norm_num)
  linarith

private lemma not_qualifying_step_check :
    ∀ k ∈ Finset.Icc 1 61,
      k = 9 ∨ k = 52 ∨ k = 61 ∨
      let z := (k * 10 ^ 10) / 6931471808
      (1000 * z + 31) * 6931471808 ≤ k * 10 ^ 13 ∧
      k * 10 ^ 13 + 31 * 6931471803 ≤ (z + 1) * 1000 * 6931471803 := by
  decide

private lemma not_qualifying_step {n k : ℕ} (hn : 50 ≤ n) (hq : qualifyingIndex n)
    (hk1 : 1 ≤ k) (hk61 : k ≤ 61) (hk9 : k ≠ 9) (hk52 : k ≠ 52) (hk61' : k ≠ 61) :
    ¬ qualifyingIndex (n + k) := by
  have hchk := not_qualifying_step_check k (Finset.mem_Icc.mpr ⟨hk1, hk61⟩)
  rcases hchk with rfl | rfl | rfl | hchk
  · exact absurd rfl hk9
  · exact absurd rfl hk52
  · exact absurd rfl hk61'
  dsimp only at hchk
  set z_k : ℕ := (k * 10 ^ 10) / 6931471808
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h1R : ((z_k : ℝ) + 31 / 1000) * 0.6931471808 ≤ (k : ℝ) := by
    have hnat : ((1000 * z_k + 31) * 6931471808 : ℝ) ≤ (k * 10 ^ 13 : ℝ) := by
      exact_mod_cast hchk.1
    linarith
  have h2R : (k : ℝ) ≤ ((z_k : ℝ) + 1 - 31 / 1000) * 0.6931471803 := by
    have hnat : (k * 10 ^ 13 + 31 * 6931471803 : ℝ) ≤ ((z_k + 1) * 1000 * 6931471803 : ℝ) := by
      exact_mod_cast hchk.2
    linarith
  have hk_lo : (z_k : ℝ) + 31 / 1000 < (k : ℝ) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have hpos : 0 < (z_k : ℝ) + 31 / 1000 := by positivity
    have hmul : ((z_k : ℝ) + 31 / 1000) * Real.log 2 <
        ((z_k : ℝ) + 31 / 1000) * 0.6931471808 :=
      mul_lt_mul_of_pos_left hlog2_hi hpos
    linarith
  have hk_hi : (k : ℝ) / Real.log 2 < (z_k : ℝ) + 1 - 31 / 1000 := by
    rw [div_lt_iff₀ hlog2_pos]
    have hpos : 0 < (z_k : ℝ) + 1 - 31 / 1000 := by
      have : (0 : ℝ) ≤ (z_k : ℝ) := Nat.cast_nonneg _
      linarith
    have hmul : ((z_k : ℝ) + 1 - 31 / 1000) * 0.6931471803 <
        ((z_k : ℝ) + 1 - 31 / 1000) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_lo hpos
    linarith
  have hn1 : 1 ≤ n := by omega
  have hnq := (qualifying_iff_fract hn1).mp hq
  have hWn : W n < (308 / 10000 : ℝ) := W_bound_50 hn
  have hWnk : W (n + k) < (308 / 10000 : ℝ) := W_bound_50 (by omega)
  set yn : ℝ := ((n : ℝ) + 2) / Real.log 2
  set ynk : ℝ := (((n + k : ℕ) : ℝ) + 2) / Real.log 2
  have hynk_eq : ynk = yn + (k : ℝ) / Real.log 2 := by
    unfold ynk yn; push_cast; ring
  have hxn_nn : 0 ≤ Int.fract yn := Int.fract_nonneg yn
  have hxn_lt : Int.fract yn < 308 / 10000 := lt_trans hnq hWn
  have hy_sub : yn - Int.fract yn = (⌊yn⌋ : ℝ) := by rw [Int.fract]; ring
  have hynk_lo : ((⌊yn⌋ + (z_k : ℤ) : ℤ) : ℝ) + 31 / 1000 < ynk := by
    push_cast; linarith
  have hynk_hi : ynk < ((⌊yn⌋ + (z_k : ℤ) : ℤ) : ℝ) + 1 := by
    push_cast; linarith
  have hfl_nk : ⌊ynk⌋ = ⌊yn⌋ + (z_k : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ 31 / 1000 := by norm_num
      linarith
    · exact hynk_hi
  have hfr_nk : W (n + k) < Int.fract ynk := by
    rw [Int.fract, hfl_nk]; push_cast; linarith
  rw [qualifying_iff_fract (by omega)]
  change ¬ Int.fract ynk < W (n + k)
  linarith

private lemma step_from_50 {n : ℕ} (hn : 50 ≤ n) (hq : qualifyingIndex n) :
    (qualifyingIndex (n + 9) ∧ ∀ i, n < i → i < n + 9 → ¬ qualifyingIndex i) ∨
    (qualifyingIndex (n + 52) ∧ ∀ i, n < i → i < n + 52 → ¬ qualifyingIndex i) ∨
    (qualifyingIndex (n + 61) ∧ ∀ i, n < i → i < n + 61 → ¬ qualifyingIndex i) := by
  by_cases h9 : qualifyingIndex (n + 9)
  · left
    refine ⟨h9, fun i hi1 hi2 => ?_⟩
    have hi_eq : i = n + (i - n) := by omega
    rw [hi_eq]
    exact not_qualifying_step hn hq (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h52 : qualifyingIndex (n + 52)
    · right; left
      refine ⟨h52, fun i hi1 hi2 => ?_⟩
      by_cases hi9 : i = n + 9
      · subst hi9; exact h9
      · have hi_eq : i = n + (i - n) := by omega
        rw [hi_eq]
        exact not_qualifying_step hn hq (by omega) (by omega) (by omega) (by omega) (by omega)
    · right; right
      have hn1 : 1 ≤ n := by omega
      have hnq := (qualifying_iff_fract hn1).mp hq
      have hWn : W n < (308 / 10000 : ℝ) := W_bound_50 hn
      set yn : ℝ := ((n : ℝ) + 2) / Real.log 2
      have hxn_nn : 0 ≤ Int.fract yn := Int.fract_nonneg yn
      have hxn_lt308 : Int.fract yn < 308 / 10000 := lt_trans hnq hWn
      have hy_sub : yn - Int.fract yn = (⌊yn⌋ : ℝ) := by rw [Int.fract]; ring
      have hlog2_lo := Real.log_two_gt_d9
      have hlog2_hi := Real.log_two_lt_d9
      have hlog2_pos : 0 < Real.log 2 := by linarith
      have hxn_lt_cut : Int.fract yn < 1575 / 100000 := by
        by_contra hge
        push Not at hge
        have h9_lo : (13 : ℝ) - 1575 / 100000 < (9 : ℝ) / Real.log 2 := by
          rw [lt_div_iff₀ hlog2_pos]; nlinarith
        have h9_hi : (9 : ℝ) / Real.log 2 < (13 : ℝ) - 1574 / 100000 := by
          rw [div_lt_iff₀ hlog2_pos]; nlinarith
        set y9 : ℝ := (((n + 9 : ℕ) : ℝ) + 2) / Real.log 2
        have hy9_eq : y9 = yn + (9 : ℝ) / Real.log 2 := by
          unfold y9 yn; push_cast; ring
        have hy9_lo : ((⌊yn⌋ + 13 : ℤ) : ℝ) ≤ y9 := by
          push_cast; linarith
        have hy9_hi : y9 < ((⌊yn⌋ + 13 : ℤ) : ℝ) + 1506 / 100000 := by
          push_cast; linarith
        have hfl9 : ⌊y9⌋ = ⌊yn⌋ + 13 := by
          rw [Int.floor_eq_iff]
          exact ⟨hy9_lo, by push_cast at hy9_hi ⊢; linarith⟩
        have hfr9 : Int.fract y9 < 1506 / 100000 := by
          rw [Int.fract, hfl9]; push_cast at hy9_hi ⊢; linarith
        have hW9 := W_gt_const (n := n + 9) (by omega)
        have hq9 : qualifyingIndex (n + 9) := by
          rw [qualifying_iff_fract (by omega)]
          change Int.fract y9 < W (n + 9)
          linarith
        exact h9 hq9
      have h61_lo : (88 : ℝ) + 43 / 10000 < (61 : ℝ) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]; nlinarith
      have h61_hi : (61 : ℝ) / Real.log 2 < (88 : ℝ) + 45 / 10000 := by
        rw [div_lt_iff₀ hlog2_pos]; nlinarith
      set y61 : ℝ := (((n + 61 : ℕ) : ℝ) + 2) / Real.log 2
      have hy61_eq : y61 = yn + (61 : ℝ) / Real.log 2 := by
        unfold y61 yn; push_cast; ring
      have hy61_lo : ((⌊yn⌋ + 88 : ℤ) : ℝ) ≤ y61 := by
        push_cast; linarith
      have hy61_hi : y61 < ((⌊yn⌋ + 88 : ℤ) : ℝ) + 2025 / 100000 := by
        push_cast; linarith
      have hfl61 : ⌊y61⌋ = ⌊yn⌋ + 88 := by
        rw [Int.floor_eq_iff]
        exact ⟨hy61_lo, by push_cast at hy61_hi ⊢; linarith⟩
      have hfr61 : Int.fract y61 < 2025 / 100000 := by
        rw [Int.fract, hfl61]; push_cast at hy61_hi ⊢; linarith
      have hW61 := W_gt_const (n := n + 61) (by omega)
      have hq61 : qualifyingIndex (n + 61) := by
        rw [qualifying_iff_fract (by omega)]
        change Int.fract y61 < W (n + 61)
        linarith
      refine ⟨hq61, fun i hi1 hi2 => ?_⟩
      by_cases hi9 : i = n + 9
      · subst hi9; exact h9
      · by_cases hi52 : i = n + 52
        · subst hi52; exact h52
        · have hi_eq : i = n + (i - n) := by omega
          rw [hi_eq]
          exact not_qualifying_step hn hq (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma qualifying_infinite : (Set.ofPred qualifyingIndex).Infinite := by
  intro hf
  let F : Finset ℕ := hf.toFinset
  have h50_mem : 50 ∈ F := hf.mem_toFinset.mpr qualifying_50
  have hne : F.Nonempty := ⟨50, h50_mem⟩
  let M : ℕ := F.max' hne
  have hM_mem : M ∈ F := Finset.max'_mem F hne
  have hM_q : qualifyingIndex M := hf.mem_toFinset.mp hM_mem
  have hM_50 : 50 ≤ M := Finset.le_max' F 50 h50_mem
  rcases step_from_50 hM_50 hM_q with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩
  · have := Finset.le_max' F (M + 9) (hf.mem_toFinset.mpr hq); omega
  · have := Finset.le_max' F (M + 52) (hf.mem_toFinset.mpr hq); omega
  · have := Finset.le_max' F (M + 61) (hf.mem_toFinset.mpr hq); omega

private lemma nth_ge_50 (k : ℕ) : 50 ≤ Nat.nth qualifyingIndex k := by
  have h0_mem : qualifyingIndex (Nat.nth qualifyingIndex 0) :=
    Nat.nth_mem_of_infinite qualifying_infinite 0
  have h0_ge : 50 ≤ Nat.nth qualifyingIndex 0 := by
    by_contra hlt
    push Not at hlt
    have h1 : 1 ≤ Nat.nth qualifyingIndex 0 := h0_mem.1
    exact not_qualifying_small h1 (by omega) h0_mem
  exact h0_ge.trans ((Nat.nth_strictMono qualifying_infinite).monotone (Nat.zero_le k))

end OMA.Proof_a172470

theorem OMA.solution : type_of% @OMA.S_oeis_a172470.main := by
  intro n hn
  have hn_sub : (n + 1) - 1 = (n - 1) + 1 := by omega
  change Nat.nth OMA.S_oeis_a172470.qualifyingIndex ((n + 1) - 1) -
      Nat.nth OMA.S_oeis_a172470.qualifyingIndex (n - 1) = 9 ∨
    Nat.nth OMA.S_oeis_a172470.qualifyingIndex ((n + 1) - 1) -
      Nat.nth OMA.S_oeis_a172470.qualifyingIndex (n - 1) = 52 ∨
    Nat.nth OMA.S_oeis_a172470.qualifyingIndex ((n + 1) - 1) -
      Nat.nth OMA.S_oeis_a172470.qualifyingIndex (n - 1) = 61
  rw [hn_sub]
  set k : ℕ := n - 1
  set a : ℕ := Nat.nth OMA.S_oeis_a172470.qualifyingIndex k
  set b : ℕ := Nat.nth OMA.S_oeis_a172470.qualifyingIndex (k + 1)
  have hinf := OMA.Proof_a172470.qualifying_infinite
  have ha50 : 50 ≤ a := OMA.Proof_a172470.nth_ge_50 k
  have haq : OMA.S_oeis_a172470.qualifyingIndex a := Nat.nth_mem_of_infinite hinf k
  have hbq : OMA.S_oeis_a172470.qualifyingIndex b := Nat.nth_mem_of_infinite hinf (k + 1)
  have hab : a < b := Nat.nth_strictMono hinf (Nat.lt_succ_self k)
  rcases OMA.Proof_a172470.step_from_50 ha50 haq with ⟨hq, hnone⟩ | ⟨hq, hnone⟩ | ⟨hq, hnone⟩
  · have hb_le : b ≤ a + 9 := by
      by_contra hlt
      push Not at hlt
      have := Nat.le_nth_of_lt_nth_succ hlt hq
      omega
    have hb_eq : b = a + 9 := by
      by_contra hne
      exact hnone b hab (by omega) hbq
    left; omega
  · have hb_le : b ≤ a + 52 := by
      by_contra hlt
      push Not at hlt
      have := Nat.le_nth_of_lt_nth_succ hlt hq
      omega
    have hb_eq : b = a + 52 := by
      by_contra hne
      exact hnone b hab (by omega) hbq
    right; left; omega
  · have hb_le : b ≤ a + 61 := by
      by_contra hlt
      push Not at hlt
      have := Nat.le_nth_of_lt_nth_succ hlt hq
      omega
    have hb_eq : b = a + 61 := by
      by_contra hne
      exact hnone b hab (by omega) hbq
    right; right; omega

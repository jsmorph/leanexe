import Demos.LineRating.Theorems
import Demos.LineRating.Examples
import Demos.LineRating.NetworkTheorems
import Demos.LineRating.NetworkExamples
import Demos.LineRating.NetworkWscc
import Demos.LineRating.NetworkRamp
import Demos.LineRating.NetworkRampExamples
import Demos.LineRating.Module
import Demos.LineRating.AssessTheorems
import Demos.LineRating.AssessExamples

/-! The axioms of the line rating authorizer's and the network check's theorems, of the DC model's
theorems, and of their module's theorems, which must be `propext`, `Classical.choice`, and
`Quot.sound`. -/

#print axioms Demos.LineRating.Spec.leastAttack_le
#print axioms Demos.LineRating.Spec.leastAttack_attained
#print axioms Demos.LineRating.Spec.coolCoeff_mono
#print axioms Demos.LineRating.Spec.coolCoeff_angle_zero
#print axioms Demos.LineRating.Spec.steady_safe
#print axioms Demos.LineRating.Spec.short_safe
#print axioms Demos.LineRating.Spec.admitted_exists
#print axioms Demos.LineRating.Rate.lineAzimuth_eq
#print axioms Demos.LineRating.Rate.attack_eq
#print axioms Demos.LineRating.Rate.lowWind_of
#print axioms Demos.LineRating.Rate.inputValid_admits
#print axioms Demos.LineRating.Rate.rateWith_iff
#print axioms Demos.LineRating.Rate.rateWith_rating
#print axioms Demos.LineRating.Rate.rateWith_sound
#print axioms Demos.LineRating.Rate.shortWith_iff
#print axioms Demos.LineRating.Rate.shortWith_duration
#print axioms Demos.LineRating.Rate.shortWith_sound
#print axioms Demos.LineRating.Theorems.line_valid
#print axioms Demos.LineRating.Words.profileOf_eq
#print axioms Demos.LineRating.Theorems.lineProfile_eq
#print axioms Demos.LineRating.Theorems.line_count
#print axioms Demos.LineRating.Theorems.line_azimuths
#print axioms Demos.LineRating.Theorems.line_low_wind
#print axioms Demos.LineRating.Theorems.rate_sound
#print axioms Demos.LineRating.Theorems.rate_rating
#print axioms Demos.LineRating.Theorems.rate_admits
#print axioms Demos.LineRating.Theorems.short_sound
#print axioms Demos.LineRating.Theorems.short_duration
#print axioms Demos.LineRating.Theorems.short_admits
#print axioms Demos.LineRating.Examples.example_summer
#print axioms Demos.LineRating.Examples.example_cold
#print axioms Demos.LineRating.Examples.example_calm
#print axioms Demos.LineRating.Examples.example_hot
#print axioms Demos.LineRating.Examples.example_ambient
#print axioms Demos.LineRating.Examples.example_length
#print axioms Demos.LineRating.Examples.example_short
#print axioms Demos.LineRating.Examples.example_short_warm
#print axioms Demos.LineRating.Examples.example_short_full
#print axioms Demos.LineRating.Examples.example_short_idle
#print axioms Demos.LineRating.Examples.example_short_range
#print axioms Demos.LineRating.Examples.example_direction_range
#print axioms Demos.LineRating.Examples.example_cross
#print axioms Demos.LineRating.Examples.example_axis
#print axioms Demos.LineRating.Examples.example_line_range
#print axioms Demos.LineRating.Examples.example_lines
#print axioms Demos.LineRating.Examples.example_lines_rest
#print axioms Demos.LineRating.Examples.example_line_order
#print axioms Demos.LineRating.Examples.example_attack_zero
#print axioms Demos.LineRating.Examples.example_attack_wrap
#print axioms Demos.LineRating.Examples.example_attack_reverse
#print axioms Demos.LineRating.Examples.example_attack_near
#print axioms Demos.LineRating.Examples.example_width_range
#print axioms Demos.LineRating.Examples.example_low_wind
#print axioms Demos.LineRating.Network.Spec.flow_within
#print axioms Demos.LineRating.Network.Spec.secure_lines_safe
#print axioms Demos.LineRating.Network.DC.approx_within
#print axioms Demos.LineRating.Network.DC.flow_within_dc
#print axioms Demos.LineRating.Network.DC.secure_lines_safe_dc
#print axioms Demos.LineRating.Network.DC.outflow_eq
#print axioms Demos.LineRating.Network.DC.angles_eq
#print axioms Demos.LineRating.Network.DC.solves_of
#print axioms Demos.LineRating.Network.DC.flow_eq
#print axioms Demos.LineRating.Network.DC.approximates_of
#print axioms Demos.LineRating.Network.Words.checkWith_iff
#print axioms Demos.LineRating.Network.Words.checkWith_overload
#print axioms Demos.LineRating.Network.Words.checkWith_sound
#print axioms Demos.LineRating.Network.Theorems.grid_valid
#print axioms Demos.LineRating.Network.Theorems.check_iff
#print axioms Demos.LineRating.Network.Theorems.check_overload
#print axioms Demos.LineRating.Network.Theorems.check_sound
#print axioms Demos.LineRating.Network.Theorems.network_safe
#print axioms Demos.LineRating.Network.Wscc.wscc_valid
#print axioms Demos.LineRating.Network.Wscc.checkWscc_iff
#print axioms Demos.LineRating.Network.Wscc.checkWscc_overload
#print axioms Demos.LineRating.Network.Wscc.checkWscc_sound
#print axioms Demos.LineRating.Network.Wscc.model_valid
#print axioms Demos.LineRating.Network.Wscc.wscc_left
#print axioms Demos.LineRating.Network.Wscc.wscc_right
#print axioms Demos.LineRating.Network.Wscc.wscc_rounded
#print axioms Demos.LineRating.Network.Wscc.wscc_ptdf
#print axioms Demos.LineRating.Network.Wscc.wscc_solvable
#print axioms Demos.LineRating.Network.Wscc.wscc_flow_unique
#print axioms Demos.LineRating.Network.Wscc.wscc_approximates
#print axioms Demos.LineRating.Network.Wscc.wscc_margin_le
#print axioms Demos.LineRating.Network.Wscc.checkWscc_sound_dc
#print axioms Demos.LineRating.Network.Wscc.network_wscc_safe
#print axioms Demos.LineRating.Network.Ramp.inRamp_left
#print axioms Demos.LineRating.Network.Ramp.inRamp_right
#print axioms Demos.LineRating.Network.Ramp.inRamp_iff
#print axioms Demos.LineRating.Network.Ramp.ramp_flow_within_dc
#print axioms Demos.LineRating.Network.Ramp.checkWscc_ramp_dc
#print axioms Demos.LineRating.Network.Ramp.network_wscc_ramp_safe
#print axioms Demos.LineRating.Network.Examples.example_summer
#print axioms Demos.LineRating.Network.Examples.example_cold
#print axioms Demos.LineRating.Network.Examples.example_mixed
#print axioms Demos.LineRating.Network.Examples.example_second
#print axioms Demos.LineRating.Network.Examples.example_order
#print axioms Demos.LineRating.Network.Examples.example_length
#print axioms Demos.LineRating.Network.Examples.example_wscc_cold
#print axioms Demos.LineRating.Network.Examples.example_wscc_833
#print axioms Demos.LineRating.Network.Examples.example_wscc_mixed
#print axioms Demos.LineRating.Network.Examples.example_wscc_summer
#print axioms Demos.LineRating.Network.Examples.example_wscc_transformer
#print axioms Demos.LineRating.Network.Examples.example_wscc_length
#print axioms Demos.LineRating.Network.RampExamples.example_ramp_before
#print axioms Demos.LineRating.Network.RampExamples.example_ramp_after
#print axioms Demos.LineRating.Network.RampExamples.example_ramp_cover
#print axioms Demos.LineRating.Module.linerating_exports
#print axioms Demos.LineRating.Module.rate_call
#print axioms Demos.LineRating.Module.short_call
#print axioms Demos.LineRating.Module.check_call
#print axioms Demos.LineRating.Module.checkWscc_call
#print axioms Demos.LineRating.Module.linerating_rate
#print axioms Demos.LineRating.Module.linerating_short
#print axioms Demos.LineRating.Module.linerating_check
#print axioms Demos.LineRating.Module.linerating_checkWscc
#print axioms Demos.LineRating.Assess.kappa_bound
#print axioms Demos.LineRating.Assess.power_lt_iff
#print axioms Demos.LineRating.Assess.assess_lines
#print axioms Demos.LineRating.Assess.checkInput_box
#print axioms Demos.LineRating.Assess.assess_iff
#print axioms Demos.LineRating.Assess.assess_length
#print axioms Demos.LineRating.Assess.assess_version
#print axioms Demos.LineRating.Assess.assess_rating
#print axioms Demos.LineRating.Assess.assess_index
#print axioms Demos.LineRating.Assess.assess_saturated
#print axioms Demos.LineRating.Assess.assess_check_rejected
#print axioms Demos.LineRating.Assess.fault_limit
#print axioms Demos.LineRating.Assess.assess_zero_limit
#print axioms Demos.LineRating.Assess.assess_limit_premise
#print axioms Demos.LineRating.Assess.assess_safe
#print axioms Demos.LineRating.Assess.assess_ramp_safe
#print axioms Demos.LineRating.AssessExamples.example_assess_cold
#print axioms Demos.LineRating.AssessExamples.example_assess_summer
#print axioms Demos.LineRating.AssessExamples.example_assess_length
#print axioms Demos.LineRating.Module.assess_export
#print axioms Demos.LineRating.Module.assess_callSpec
#print axioms Demos.LineRating.Module.linerating_assess

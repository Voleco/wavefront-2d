import numpy as np
from manim import *

# ============================================================
# Pure Rational Cayley Map: Q_{>0}^2 --DLog_B--> Q^2 --R1xR1--> S^1(Q)^2
# ============================================================

TORUS_CENTER = np.array([3.15, 0.0, -0.25])
TORUS_SCALE = 0.94
SHEET_SCALE = 0.56
SHEET_HALF = PI * SHEET_SCALE  # ~1.76
VIEW_MAX = 4.4


def stereo_from_q4(x1: float, x2: float, x3: float, x4: float) -> np.ndarray:
    """
    Stereographic projection of the rational Clifford torus
    X1^2 + X2^2 = 1, X3^2 + X4^2 = 1 (in Q^4) into R^3, placed on the right half.
    """
    denom = np.sqrt(2.0) - x4
    return TORUS_CENTER + TORUS_SCALE * np.array([x1 / denom, x2 / denom, x3 / denom])


def clifford_pt(u: float, v: float) -> np.ndarray:
    """Point on the 3D Clifford torus at Cayley angles (u, v) = (2*arctan(DLog_B x), 2*arctan(DLog_B w))."""
    return stereo_from_q4(np.cos(u), np.sin(u), np.cos(v), np.sin(v))


def flat_sheet_pt(u: float, v: float) -> np.ndarray:
    """Straightened log-Cayley square (theta_x, theta_w) in [-pi, pi]^2 on the right half."""
    return TORUS_CENTER + np.array([u * SHEET_SCALE, 0.0, v * SHEET_SCALE])


def raw_xw_sheet_pt(x: float, w: float) -> np.ndarray:
    """Raw (x, w) in [0, VIEW_MAX]^2 placed on the right half before applying DLog_B."""
    ux = ((x / VIEW_MAX) * 2.0 - 1.0) * SHEET_HALF
    uz = ((w / VIEW_MAX) * 2.0 - 1.0) * SHEET_HALF
    return TORUS_CENTER + np.array([ux, 0.0, uz])


def make_curve(
    pts: list[np.ndarray], color, width: float = 2.5, opacity: float = 1.0
) -> VMobject:
    m = VMobject()
    m.set_points_as_corners(pts)
    m.set_stroke(color=color, width=width, opacity=opacity)
    return m


def angle_to_positive_coord(th: float) -> float | None:
    """
    Inverse Cayley readout: theta -> tau = tan(theta/2) -> x = exp(tau).
    Returns None when the point escapes toward infinity / 0+ across the horizon.
    """
    t = ((th + PI) % TAU) - PI
    if abs(t) > PI - 0.12:
        return None
    tau = np.tan(t / 2.0)
    if abs(tau) > 2.5:
        return None
    return float(np.exp(tau))


# ============================================================
# Video 3 (v4): Copy (x,w) -> Explicit DLog_B Straighten -> Seam -> Slow Curl -> Sync
# ============================================================


class RationalCliffordTorusScene(ThreeDScene):
    def construct(self):
        self.camera.background_color = "#0D1117"

        # Camera looks from -Y toward +Y tilted up by 64 deg
        self.set_camera_orientation(phi=64 * DEGREES, theta=-90 * DEGREES)

        # --------------------------------------------------------
        # 1. Fixed 2D HUD Header
        # --------------------------------------------------------
        title = Text(
            "2D Rational Quadrant (x, w)  ⟺  3D Clifford Torus",
            font_size=26,
            weight=BOLD,
            color=WHITE,
        ).to_edge(UP, buff=0.22)

        subtitle = MathTex(
            r"(x, w) \in \mathbb{Q}_{>0}^2 \;\xrightarrow{\;\mathrm{DLog}_B\;}\; (\tau_x, \tau_w) \in \mathbb{Q}^2"
            r"\;\xrightarrow{\;R_1 \times R_1\;}\; S^1(\mathbb{Q}) \times S^1(\mathbb{Q}) \subset \mathbb{Q}^4",
            font_size=19,
            color=BLUE_A,
        ).next_to(title, DOWN, buff=0.07)

        self.add_fixed_in_frame_mobjects(title, subtitle)
        self.play(FadeIn(title), FadeIn(subtitle), run_time=0.8)

        # Helper to swap bottom HUD caption cleanly
        current_cap = None

        def set_caption(mob, run_time=0.45):
            nonlocal current_cap
            mob.to_edge(DOWN, buff=0.20)
            self.add_fixed_in_frame_mobjects(mob)
            if current_cap is None:
                self.play(FadeIn(mob), run_time=run_time)
            else:
                old = current_cap
                self.play(FadeOut(old), FadeIn(mob), run_time=run_time)
                self.remove_fixed_in_frame_mobjects(old)
            current_cap = mob

        # --------------------------------------------------------
        # 2. LEFT PANEL (Permanent 2D Fixed-in-Frame (x, w) Plane)
        # --------------------------------------------------------
        left_axes = Axes(
            x_range=[0, VIEW_MAX, 1],
            y_range=[0, VIEW_MAX, 1],
            x_length=4.45,
            y_length=4.45,
            axis_config={
                "include_numbers": True,
                "font_size": 17,
                "color": GRAY_B,
                "stroke_width": 1.5,
                "tip_length": 0.16,
            },
        ).move_to([-3.65, -0.32, 0])

        lx_lbl = MathTex("x", font_size=25, color=GRAY_A).next_to(
            left_axes.x_axis.get_end(), RIGHT, buff=0.08
        )
        lw_lbl = MathTex("w", font_size=25, color=GRAY_A).next_to(
            left_axes.y_axis.get_end(), UP, buff=0.06
        )
        left_hdr = Text(
            "2D State Space  (x, w) ∈ ℚ²₊",
            font_size=16,
            color=TEAL_B,
            weight=BOLD,
        ).next_to(left_axes, UP, buff=0.28)

        # Teal ray x = w on 2D plane
        ray_2d = Line(
            left_axes.c2p(0.05, 0.05),
            left_axes.c2p(VIEW_MAX - 0.1, VIEW_MAX - 0.1),
            color=TEAL_A,
            stroke_width=3.6,
        )
        ray_2d_lbl = MathTex(r"x = w", font_size=20, color=TEAL_A).move_to(
            left_axes.c2p(3.55, 4.05)
        )

        # Gold hyperbola xw = 1 on 2D plane
        hyp_2d = left_axes.plot(
            lambda x: 1.0 / x,
            x_range=[1.0 / (VIEW_MAX - 0.1), VIEW_MAX - 0.1],
            color=GOLD_C,
            stroke_width=3.8,
        )
        hyp_2d_lbl = MathTex(r"xw = 1", font_size=20, color=GOLD_B).move_to(
            left_axes.c2p(3.40, 0.62)
        )

        # Origin (1, 1) on 2D plane
        dot_11_2d = Dot(left_axes.c2p(1.0, 1.0), radius=0.075, color=WHITE)
        lbl_11_2d = MathTex(r"(1,1)", font_size=18, color=WHITE).next_to(
            dot_11_2d, UL, buff=0.06
        )

        # Center bridge arrow + Dynamic Right Header
        bridge_arrow = Arrow(
            [-0.78, -0.32, 0],
            [0.52, -0.32, 0],
            color=BLUE_B,
            stroke_width=2.6,
            max_tip_length_to_length_ratio=0.18,
        )
        bridge_lbl = MathTex(r"\text{copy}", font_size=20, color=GRAY_A).next_to(
            bridge_arrow, UP, buff=0.08
        )

        right_hdr = Text(
            "Copy of (x, w) Plane",
            font_size=16,
            color=TEAL_B,
            weight=BOLD,
        ).move_to([3.25, left_hdr.get_y(), 0])

        # Infinity escape warning badge on 2D panel (hidden initially)
        inf_badge_bg = RoundedRectangle(
            width=2.25,
            height=0.44,
            corner_radius=0.10,
            fill_color="#3D1214",
            fill_opacity=0.90,
            stroke_color=RED_C,
            stroke_width=1.6,
        )
        inf_badge_txt = Text(
            "2D: escaped to ∞ !", font_size=14, color=RED_B, weight=BOLD
        ).move_to(inf_badge_bg)
        inf_badge = VGroup(inf_badge_bg, inf_badge_txt).move_to(
            left_axes.c2p(2.2, 3.85)
        )
        inf_badge.set_opacity(0.0)

        left_panel_all = VGroup(
            left_axes,
            lx_lbl,
            lw_lbl,
            left_hdr,
            ray_2d,
            ray_2d_lbl,
            hyp_2d,
            hyp_2d_lbl,
            dot_11_2d,
            lbl_11_2d,
            bridge_arrow,
            inf_badge,
        )
        self.add_fixed_in_frame_mobjects(left_panel_all, bridge_lbl, right_hdr)

        self.play(
            FadeIn(left_axes),
            FadeIn(lx_lbl),
            FadeIn(lw_lbl),
            FadeIn(left_hdr),
            Create(ray_2d),
            FadeIn(ray_2d_lbl),
            Create(hyp_2d),
            FadeIn(hyp_2d_lbl),
            FadeIn(dot_11_2d),
            FadeIn(lbl_11_2d),
            run_time=1.2,
        )
        set_caption(
            Text(
                "Step 1: Make an exact copy of the 2D (x, w) plane (with the curved hyperbola xw = 1)",
                font_size=15,
                color=GRAY_A,
            )
        )
        self.wait(0.5)

        # --------------------------------------------------------
        # 3. STEP 1: Copy Raw (x, w) Plane -> Slide to Right
        # --------------------------------------------------------
        thetas = np.linspace(-PI, PI, 88)

        # Background sheet (same resolution across raw -> straightened -> torus)
        raw_surf = Surface(
            lambda u, v: flat_sheet_pt(u, v),
            u_range=[-PI, PI],
            v_range=[-PI, PI],
            resolution=(30, 22),
            fill_color=BLUE_E,
            fill_opacity=0.18,
            stroke_color=BLUE_D,
            stroke_width=0.32,
            stroke_opacity=0.28,
        )
        flat_surf = Surface(
            lambda u, v: flat_sheet_pt(u, v),
            u_range=[-PI, PI],
            v_range=[-PI, PI],
            resolution=(30, 22),
            fill_color=BLUE_E,
            fill_opacity=0.22,
            stroke_color=BLUE_D,
            stroke_width=0.40,
            stroke_opacity=0.40,
        )
        torus_surf = Surface(
            lambda u, v: clifford_pt(u, v),
            u_range=[-PI, PI],
            v_range=[-PI, PI],
            resolution=(30, 22),
            fill_color=BLUE_E,
            fill_opacity=0.20,
            stroke_color=BLUE_D,
            stroke_width=0.38,
            stroke_opacity=0.35,
        )

        # Explicit (x, w) reference grid lines (values 0.5, 1, 2, 3, 4) to show DLog_B warping!
        grid_vals = [0.5, 1.0, 2.0, 3.0, 4.0]
        raw_grid = VGroup()
        log_grid = VGroup()
        for val in grid_vals:
            u_log = 2.0 * np.arctan(np.log(val))
            op = 0.55 if val == 1.0 else 0.30
            wd = 1.6 if val == 1.0 else 1.0
            # Vertical line x = val
            raw_grid.add(
                make_curve(
                    [raw_xw_sheet_pt(val, 0.0), raw_xw_sheet_pt(val, VIEW_MAX)],
                    GRAY_B,
                    width=wd,
                    opacity=op,
                )
            )
            log_grid.add(
                make_curve(
                    [flat_sheet_pt(u_log, -PI), flat_sheet_pt(u_log, PI)],
                    BLUE_C,
                    width=wd,
                    opacity=op,
                )
            )
            # Horizontal line w = val
            raw_grid.add(
                make_curve(
                    [raw_xw_sheet_pt(0.0, val), raw_xw_sheet_pt(VIEW_MAX, val)],
                    GRAY_B,
                    width=wd,
                    opacity=op,
                )
            )
            log_grid.add(
                make_curve(
                    [flat_sheet_pt(-PI, u_log), flat_sheet_pt(PI, u_log)],
                    TEAL_C,
                    width=wd,
                    opacity=op,
                )
            )

        # Raw curves on the copied (x, w) plane
        xs_ray = np.linspace(0.05, VIEW_MAX - 0.05, 88)
        raw_teal = make_curve(
            [raw_xw_sheet_pt(x, x) for x in xs_ray], TEAL_A, width=4.0
        )

        s_hyp = np.linspace(-np.log(VIEW_MAX - 0.08), np.log(VIEW_MAX - 0.08), 88)
        raw_gold = make_curve(
            [raw_xw_sheet_pt(np.exp(s), np.exp(-s)) for s in s_hyp], GOLD_C, width=4.4
        )

        raw_dot_11 = Dot3D(raw_xw_sheet_pt(1.0, 1.0), radius=0.085, color=WHITE)

        # Straightened log-Cayley curves on [-pi, pi]^2
        flat_teal = make_curve([flat_sheet_pt(t, t) for t in thetas], TEAL_A, width=4.2)
        flat_gold = make_curve(
            [flat_sheet_pt(t, -t) for t in thetas], GOLD_C, width=4.4
        )
        flat_dot_11 = Dot3D(flat_sheet_pt(0.0, 0.0), radius=0.085, color=WHITE)

        # Final 3D Clifford torus curves
        torus_teal = make_curve([clifford_pt(t, t) for t in thetas], TEAL_A, width=4.8)
        torus_gold = make_curve([clifford_pt(t, -t) for t in thetas], GOLD_C, width=5.0)
        torus_dot_11 = Dot3D(clifford_pt(0.0, 0.0), radius=0.085, color=WHITE)

        # Peel the exact raw (x, w) copy from left to right
        copied_sheet = VGroup(raw_surf, raw_grid, raw_teal, raw_gold, raw_dot_11)
        copied_sheet.save_state()
        copied_sheet.shift(LEFT * 6.80).scale(0.88).set_opacity(0.0)
        self.add(copied_sheet)

        self.play(
            Restore(copied_sheet),
            FadeIn(bridge_arrow),
            FadeIn(bridge_lbl),
            FadeIn(right_hdr),
            run_time=1.45,
            rate_func=smooth,
        )
        self.wait(0.6)

        # --------------------------------------------------------
        # 4. STEP 2 (EXPLICIT!): Apply DLog_B + Cayley -> Straighten xw = 1!
        # --------------------------------------------------------
        new_bridge_lbl = MathTex(
            r"\mathrm{DLog}_B", font_size=22, color=BLUE_A
        ).next_to(bridge_arrow, UP, buff=0.08)
        new_right_hdr = Text(
            "Log-Cayley Sheet  (θₓ, θ_w) ∈ [−π, π]²",
            font_size=15,
            color=BLUE_B,
            weight=BOLD,
        ).move_to(right_hdr.get_center())

        coord_note = MathTex(
            r"\theta_x = 2\arctan(\mathrm{DLog}_B x),\quad \theta_w = 2\arctan(\mathrm{DLog}_B w)",
            font_size=16,
            color=BLUE_A,
        ).move_to([3.15, -2.25, 0])

        self.add_fixed_in_frame_mobjects(new_bridge_lbl, new_right_hdr, coord_note)
        new_bridge_lbl.set_opacity(0)
        new_right_hdr.set_opacity(0)
        coord_note.set_opacity(0)

        set_caption(
            Text(
                "Step 2: Apply DLog_B + Cayley compression — curved xw = 1 STRAIGHTENS & (1, 1) centers at (0, 0)!",
                font_size=14,
                color=GOLD_A,
                weight=BOLD,
            )
        )

        self.play(
            FadeOut(bridge_lbl),
            new_bridge_lbl.animate.set_opacity(1),
            FadeOut(right_hdr),
            new_right_hdr.animate.set_opacity(1),
            coord_note.animate.set_opacity(1),
            Transform(raw_surf, flat_surf),
            Transform(raw_grid, log_grid),
            Transform(raw_teal, flat_teal),
            Transform(raw_gold, flat_gold),
            Transform(raw_dot_11, flat_dot_11),
            run_time=2.3,
            rate_func=smooth,
        )
        self.remove_fixed_in_frame_mobjects(bridge_lbl, right_hdr)
        bridge_lbl, right_hdr = new_bridge_lbl, new_right_hdr
        self.wait(1.1)

        # --------------------------------------------------------
        # 5. STEP 3: Annotate Red Horizon Boundaries BEFORE Curling
        # --------------------------------------------------------
        flat_seam_r = make_curve(
            [flat_sheet_pt(PI, t) for t in thetas], RED_C, width=5.0, opacity=0.95
        )
        flat_seam_l = make_curve(
            [flat_sheet_pt(-PI, t) for t in thetas], RED_C, width=5.0, opacity=0.95
        )
        torus_seam_r = make_curve(
            [clifford_pt(PI, t) for t in thetas], RED_C, width=5.2, opacity=0.95
        )
        torus_seam_l = make_curve(
            [clifford_pt(-PI, t) for t in thetas], RED_C, width=5.2, opacity=0.95
        )

        seam_lbl_1 = Text(
            "Horizon Boundary  (θₓ = ±π  ⟺  +B ↔ −B)",
            font_size=13,
            color=RED_B,
            weight=BOLD,
        )
        seam_lbl_2 = Text(
            "Compressed 2D edges x → 0⁺ & x → ∞ glue together",
            font_size=12,
            color=GRAY_A,
        )
        seam_text = VGroup(seam_lbl_1, seam_lbl_2).arrange(DOWN, buff=0.05)
        seam_box = RoundedRectangle(
            width=seam_text.width + 0.28,
            height=seam_text.height + 0.20,
            corner_radius=0.10,
            fill_color="#2A1215",
            fill_opacity=0.90,
            stroke_color=RED_C,
            stroke_width=1.5,
        )
        seam_callout = VGroup(seam_box, seam_text).move_to([3.15, -2.55, 0])

        seam_arrow_l = Arrow(
            seam_callout.get_top() + LEFT * 1.15,
            [1.45, -1.78, 0],
            buff=0.05,
            color=RED_C,
            stroke_width=2.2,
            max_tip_length_to_length_ratio=0.18,
        )
        seam_arrow_r = Arrow(
            seam_callout.get_top() + RIGHT * 1.15,
            [4.85, -1.78, 0],
            buff=0.05,
            color=RED_C,
            stroke_width=2.2,
            max_tip_length_to_length_ratio=0.18,
        )
        self.add_fixed_in_frame_mobjects(seam_callout, seam_arrow_l, seam_arrow_r)

        set_caption(
            Text(
                "Step 3: The red edges θₓ = ±π are the compressed 2D infinities (x → 0⁺ & x → ∞) ready to glue",
                font_size=14,
                color=RED_B,
                weight=BOLD,
            )
        )
        self.play(
            FadeOut(coord_note),
            FadeOut(raw_grid),
            Create(flat_seam_l),
            Create(flat_seam_r),
            FadeIn(seam_callout),
            GrowArrow(seam_arrow_l),
            GrowArrow(seam_arrow_r),
            run_time=1.0,
        )
        self.remove_fixed_in_frame_mobjects(coord_note)
        self.wait(1.1)

        # --------------------------------------------------------
        # 6. STEP 4: Slow, Clear Curling into Complete 3D Clifford Torus
        # --------------------------------------------------------
        final_bridge_lbl = MathTex(
            r"R_1 \circ \mathrm{DLog}_B", font_size=19, color=BLUE_A
        ).next_to(bridge_arrow, UP, buff=0.08)
        final_right_hdr = Text(
            "3D Rational Clifford Torus  (Compact)",
            font_size=16,
            color=BLUE_B,
            weight=BOLD,
        ).move_to(right_hdr.get_center())
        self.add_fixed_in_frame_mobjects(final_bridge_lbl, final_right_hdr)
        final_bridge_lbl.set_opacity(0)
        final_right_hdr.set_opacity(0)

        set_caption(
            Text(
                "Step 4: Slowly curl [−π, π]² — both red edges meet & seal the seamless 3D Clifford torus",
                font_size=15,
                color=BLUE_A,
                weight=BOLD,
            )
        )

        self.play(
            FadeOut(seam_arrow_l),
            FadeOut(seam_arrow_r),
            FadeOut(bridge_lbl),
            final_bridge_lbl.animate.set_opacity(1),
            FadeOut(right_hdr),
            final_right_hdr.animate.set_opacity(1),
            run_time=0.4,
        )
        self.remove_fixed_in_frame_mobjects(
            seam_arrow_l, seam_arrow_r, bridge_lbl, right_hdr
        )

        self.play(
            Transform(raw_surf, torus_surf),
            Transform(raw_teal, torus_teal),
            Transform(raw_gold, torus_gold),
            Transform(flat_seam_l, torus_seam_l),
            Transform(flat_seam_r, torus_seam_r),
            Transform(raw_dot_11, torus_dot_11),
            run_time=4.2,
            rate_func=smooth,
        )
        self.wait(0.6)

        # Fade out red seam & callout -> completely seamless 3D torus
        self.play(
            FadeOut(flat_seam_l),
            FadeOut(flat_seam_r),
            FadeOut(seam_callout),
            run_time=0.85,
        )
        self.remove_fixed_in_frame_mobjects(seam_callout)

        # 360-deg showcase spin
        torus_group = VGroup(raw_surf, raw_teal, raw_gold, raw_dot_11)
        self.play(
            Rotate(torus_group, angle=TAU, axis=OUT, about_point=TORUS_CENTER),
            run_time=3.2,
            rate_func=smooth,
        )

        # --------------------------------------------------------
        # 7. SYNC DEMO 1: Moving Along the TEAL Line (x = w)
        # --------------------------------------------------------
        set_caption(
            Text(
                "Sync 1 (Teal x = w): 2D shoots to (∞, ∞) while 3D glides seamlessly around the torus!",
                font_size=15,
                color=TEAL_A,
                weight=BOLD,
            )
        )

        th_tracker = ValueTracker(0.0)

        p2d = Dot(left_axes.c2p(1.0, 1.0), radius=0.11, color=TEAL_A)
        self.add_fixed_in_frame_mobjects(p2d)
        p3d = Dot3D(clifford_pt(0.0, 0.0), radius=0.135, color=TEAL_A)

        def update_teal_2d(mob):
            val = angle_to_positive_coord(th_tracker.get_value())
            if val is not None and 0.06 <= val <= VIEW_MAX - 0.08:
                mob.move_to(left_axes.c2p(val, val))
                mob.set_opacity(1.0)
                inf_badge.set_opacity(0.0)
            else:
                mob.set_opacity(0.0)
                inf_badge.set_opacity(1.0)

        def update_teal_3d(mob):
            th = th_tracker.get_value()
            mob.move_to(clifford_pt(th, th))

        p2d.add_updater(update_teal_2d)
        p3d.add_updater(update_teal_3d)
        self.add(p3d)

        self.play(th_tracker.animate.set_value(TAU), run_time=5.2, rate_func=linear)
        self.wait(0.6)

        p2d.clear_updaters()
        p3d.clear_updaters()
        inf_badge.set_opacity(0.0)

        # --------------------------------------------------------
        # 8. SYNC DEMO 2: Moving Along the GOLD Hyperbola (xw = 1) + Spinor Flip
        # --------------------------------------------------------
        set_caption(
            Text(
                "Sync 2 (Gold xw = 1): 2D jumps (∞, 0⁺) → (0⁺, ∞), while 3D glides seamlessly & flips spin!",
                font_size=15,
                color=GOLD_A,
                weight=BOLD,
            )
        )

        th_tracker.set_value(0.0)
        p2d.move_to(left_axes.c2p(1.0, 1.0)).set_color(GOLD_A).set_opacity(1.0)
        p3d.move_to(clifford_pt(0.0, 0.0)).set_color(TEAL_A)

        def spinor_color(th: float):
            crossings = int((th + PI) // TAU)
            return TEAL_A if (crossings % 2 == 0) else ORANGE

        def update_gold_2d(mob):
            th = th_tracker.get_value()
            x_val = angle_to_positive_coord(th)
            col = spinor_color(th)
            mob.set_color(col)
            if x_val is not None:
                w_val = 1.0 / x_val
                if (
                    0.06 <= x_val <= VIEW_MAX - 0.08
                    and 0.06 <= w_val <= VIEW_MAX - 0.08
                ):
                    mob.move_to(left_axes.c2p(x_val, w_val))
                    mob.set_opacity(1.0)
                    inf_badge.set_opacity(0.0)
                    return
            mob.set_opacity(0.0)
            inf_badge.set_opacity(1.0)

        def update_gold_3d(mob):
            th = th_tracker.get_value()
            mob.move_to(clifford_pt(th, -th))
            mob.set_color(spinor_color(th))

        p2d.add_updater(update_gold_2d)
        p3d.add_updater(update_gold_3d)

        self.play(th_tracker.animate.set_value(TAU), run_time=5.4, rate_func=linear)
        p2d.clear_updaters()
        p3d.clear_updaters()
        inf_badge.set_opacity(0.0)

        # Final punchline
        set_caption(
            Text(
                "2D infinities & branch jumps are mere projection artifacts — the 3D rational torus has ZERO singularities ✓",
                font_size=14,
                color=GREEN_B,
                weight=BOLD,
            )
        )
        self.wait(2.5)

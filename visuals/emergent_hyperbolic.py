from fractions import Fraction

from manim import *

# ============================================================
# Exact Prime-Generated Free Abelian Group (Primes {2, 3, 5})
# ============================================================

PRIMES = (2, 3, 5)

FRONTIER_COLOR = GREEN_C
EXPANDED_COLOR = RED_C
J_JUMP_COLOR = BLUE_A


def prime_vec_to_frac(vec: tuple[int, ...]) -> Fraction:
    val = Fraction(1, 1)
    for p, e in zip(PRIMES, vec):
        if e > 0:
            val *= Fraction(p**e, 1)
        elif e < 0:
            val *= Fraction(1, p ** (-e))
    return val


def gen_vecs_with_len(L: int, num_primes: int = 3) -> list[tuple[int, ...]]:
    """All exponent vectors in Z^{num_primes} with exact L1-norm L."""
    if num_primes == 1:
        return [(0,)] if L == 0 else [(L,), (-L,)]
    res = []
    for e in range(-L, L + 1):
        rem = L - abs(e)
        for tail in gen_vecs_with_len(rem, num_primes - 1):
            res.append((e,) + tail)
    return res


def gen_horizon_states(
    B: int,
) -> list[tuple[tuple[int, ...], tuple[int, ...], Fraction, Fraction, int, int, bool]]:
    """
    Generate all (alpha, beta, x, w, Lx, Lw, is_equator) on horizon Omega_B: L(x) + L(w) = B.
    """
    states = []
    vecs_by_len = {k: gen_vecs_with_len(k, len(PRIMES)) for k in range(B + 1)}
    for lx in range(B + 1):
        lw = B - lx
        for a in vecs_by_len[lx]:
            x = prime_vec_to_frac(a)
            for b in vecs_by_len[lw]:
                w = prime_vec_to_frac(b)
                is_eq = x * w == 1
                states.append((a, b, x, w, lx, lw, is_eq))
    return states


# ============================================================
# Video 1 MVP: Flat Shared-Budget Lattice -> Emergent Hyperbolic Q_{>0}^2
# ============================================================


class EmergentHyperbolicScene(Scene):
    def construct(self):
        self.camera.background_color = "#0D1117"

        # --------------------------------------------------------
        # 1. Header
        # --------------------------------------------------------
        title = Text(
            "Emergent Hyperbolic Geometry from a Shared Budget",
            font_size=28,
            weight=BOLD,
            color=WHITE,
        ).to_edge(UP, buff=0.24)

        subtitle = Tex(
            r"Two Flat Prime Lattices $+$ Shared Resource $L(x) + L(w) \le B \;\Longrightarrow\;$ Hyperbolic Foliation in $\mathbb{Q}_{>0}^2$",
            font_size=22,
            color=GRAY_B,
        ).next_to(title, DOWN, buff=0.10)

        self.play(FadeIn(title, shift=DOWN * 0.15), FadeIn(subtitle), run_time=0.8)

        # --------------------------------------------------------
        # 2. Left Panel: Flat Word-Length Space (L(x), L(w))
        # --------------------------------------------------------
        MAX_B = 4
        left_axes = Axes(
            x_range=[0, MAX_B + 0.6, 1],
            y_range=[0, MAX_B + 0.6, 1],
            x_length=4.7,
            y_length=4.7,
            axis_config={
                "include_numbers": True,
                "font_size": 18,
                "color": GRAY_B,
                "stroke_width": 1.6,
                "tip_length": 0.18,
            },
        ).move_to([-3.55, -0.45, 0])

        lx_lbl = MathTex(r"L(x)", font_size=24, color=GRAY_A).next_to(
            left_axes.x_axis.get_end(), RIGHT, buff=0.10
        )
        lw_lbl = MathTex(r"L(w)", font_size=24, color=GRAY_A).next_to(
            left_axes.y_axis.get_end(), UP, buff=0.08
        )
        left_hdr = Tex(
            r"\textbf{Shared-Budget Space} (Flat $\ell_1$ Lattice)",
            font_size=24,
            color=BLUE_B,
        ).next_to(left_axes, UP, buff=0.35)

        # Subtle background integer grid on left
        left_grid = VGroup()
        for k in range(MAX_B + 1):
            for l in range(MAX_B + 1):
                if k + l <= MAX_B:
                    if k + 1 + l <= MAX_B:
                        left_grid.add(
                            Line(
                                left_axes.c2p(k, l),
                                left_axes.c2p(k + 1, l),
                                stroke_color=GRAY_D,
                                stroke_width=0.9,
                                stroke_opacity=0.45,
                            )
                        )
                    if k + l + 1 <= MAX_B:
                        left_grid.add(
                            Line(
                                left_axes.c2p(k, l),
                                left_axes.c2p(k, l + 1),
                                stroke_color=GRAY_D,
                                stroke_width=0.9,
                                stroke_opacity=0.45,
                            )
                        )

        # Critical diagonal L(x) = L(w) (sigma = 1/2)
        diag_line = DashedLine(
            left_axes.c2p(0, 0),
            left_axes.c2p(MAX_B / 2 + 0.5, MAX_B / 2 + 0.5),
            color=GOLD_C,
            stroke_width=1.8,
            stroke_opacity=0.75,
        )
        diag_lbl = MathTex(
            r"\sigma = \tfrac{1}{2}", font_size=20, color=GOLD_B
        ).next_to(diag_line.get_end(), UR, buff=0.05)

        # --------------------------------------------------------
        # 3. Right Panel: Real Rational First Quadrant (x, w) in Q_{>0}^2
        # --------------------------------------------------------
        VIEW_MAX = 4.35
        right_axes = Axes(
            x_range=[0, VIEW_MAX, 1],
            y_range=[0, VIEW_MAX, 1],
            x_length=4.7,
            y_length=4.7,
            axis_config={
                "include_numbers": True,
                "font_size": 18,
                "color": GRAY_B,
                "stroke_width": 1.6,
                "tip_length": 0.18,
            },
        ).move_to([3.45, -0.45, 0])

        rx_lbl = MathTex(r"x", font_size=26, color=GRAY_A).next_to(
            right_axes.x_axis.get_end(), RIGHT, buff=0.10
        )
        rw_lbl = MathTex(r"w", font_size=26, color=GRAY_A).next_to(
            right_axes.y_axis.get_end(), UP, buff=0.08
        )
        right_hdr = Tex(
            r"\textbf{State Space} $(x, w) \in \mathbb{Q}_{>0}^2$ (Primes $\{2,3,5\}$)",
            font_size=24,
            color=TEAL_B,
        ).next_to(right_axes, UP, buff=0.35)

        # Bridge arrow between left and right
        bridge_arrow = Arrow(
            [-0.75, -0.45, 0],
            [0.65, -0.45, 0],
            color=GRAY_B,
            stroke_width=2.5,
            max_tip_length_to_length_ratio=0.18,
        )
        bridge_lbl = MathTex(r"\pi \times \pi", font_size=20, color=GRAY_B).next_to(
            bridge_arrow, UP, buff=0.08
        )

        # Compact legend between budget badge and bridge arrow
        leg_frontier = VGroup(
            Dot(radius=0.065, color=FRONTIER_COLOR),
            Tex(r"Frontier $\Omega_B$", font_size=20, color=GREEN_B),
        ).arrange(RIGHT, buff=0.10)
        leg_expanded = VGroup(
            Dot(radius=0.065, color=EXPANDED_COLOR),
            Text("Expanded", font_size=13, color=RED_B),
        ).arrange(RIGHT, buff=0.10)
        legend = (
            VGroup(leg_frontier, leg_expanded)
            .arrange(DOWN, aligned_edge=LEFT, buff=0.12)
            .move_to([-0.05, 0.52, 0])
        )

        # Budget badge centered above the legend
        def make_budget_badge(B: int) -> VGroup:
            bg = RoundedRectangle(
                width=2.05,
                height=0.52,
                corner_radius=0.12,
                fill_color="#161B22",
                fill_opacity=0.95,
                stroke_color=FRONTIER_COLOR,
                stroke_width=2.0,
            )
            txt = MathTex(rf"B = {B}", font_size=28, color=WHITE).move_to(bg)
            return VGroup(bg, txt).move_to([-0.05, 1.38, 0])

        self.play(
            FadeIn(left_axes),
            FadeIn(lx_lbl),
            FadeIn(lw_lbl),
            FadeIn(left_hdr),
            FadeIn(left_grid),
            FadeIn(right_axes),
            FadeIn(rx_lbl),
            FadeIn(rw_lbl),
            FadeIn(right_hdr),
            FadeIn(bridge_arrow),
            FadeIn(bridge_lbl),
            FadeIn(legend),
            run_time=1.0,
        )

        # --------------------------------------------------------
        # 4. Layer-by-Layer Wavefront Growth: B = 0, 1, 2, 3, 4
        #    Latest Frontier = GREEN, Previously Expanded = RED
        # --------------------------------------------------------
        layer_notes = {
            0: "B = 0: Origin frontier (1, 1) — zero word length",
            1: "B = 1: Green frontier expands along the flat coordinate cross; origin turns red",
            2: "B = 2: Perfect Cancellation! Gold rings highlight frontier nodes locking onto xw = 1",
            3: "B = 3: Red interior grows while green frontier populates off-equator hyperbolas",
            4: "B = 4: Dense hyperbolic foliation emerges natively from L(x) + L(w) = B",
        }

        prev_left_line = None
        prev_left_dots = None
        prev_right_dots = None
        all_expanded_left = VGroup()
        all_expanded_right = VGroup()
        badge = None
        caption = None

        for B in range(MAX_B + 1):
            states = gen_horizon_states(B)

            # --- Left frontier: Horizon line Omega_B and sector dots (GREEN) ---
            left_line = None
            if B > 0:
                left_line = Line(
                    left_axes.c2p(0, B),
                    left_axes.c2p(B, 0),
                    stroke_color=FRONTIER_COLOR,
                    stroke_width=2.8,
                    z_index=4,
                )

            left_dots = VGroup()
            left_flashes = VGroup()
            for k in range(B + 1):
                is_mid = B > 0 and 2 * k == B
                pt_l = left_axes.c2p(k, B - k)
                dot = Dot(
                    pt_l,
                    radius=0.095 if is_mid else 0.070,
                    color=FRONTIER_COLOR,
                    z_index=8,
                )
                left_dots.add(dot)
                if B == 2 and is_mid:
                    left_flashes.add(
                        Circle(radius=0.18, color=GOLD_A, stroke_width=2.4).move_to(
                            pt_l
                        )
                    )

            # --- Right frontier: Rational points (x, w) inside viewport (GREEN) ---
            right_dots = VGroup()
            equator_flashes = VGroup()
            seen_coords = set()

            for a, b, x, w, lx, lw, is_eq in states:
                xf, wf = float(x), float(w)
                if 0.08 <= xf <= VIEW_MAX - 0.12 and 0.08 <= wf <= VIEW_MAX - 0.12:
                    key = (x, w)
                    if key in seen_coords:
                        continue
                    seen_coords.add(key)

                    pt = right_axes.c2p(xf, wf)
                    if is_eq:
                        r_dot = 0.080 if B <= 2 else 0.062
                    else:
                        r_dot = 0.062 if B <= 2 else (0.048 if B == 3 else 0.038)

                    d = Dot(
                        pt,
                        radius=r_dot,
                        color=FRONTIER_COLOR,
                        fill_opacity=0.95,
                        z_index=9 if is_eq else 7,
                    )
                    right_dots.add(d)

                    if B == 2 and is_eq:
                        equator_flashes.add(
                            Circle(radius=0.17, color=GOLD_A, stroke_width=2.4).move_to(
                                pt
                            )
                        )

            new_badge = make_budget_badge(B)
            new_caption = Text(
                layer_notes[B],
                font_size=15,
                color=GOLD_A if B == 2 else GRAY_A,
                weight=BOLD if B == 2 else NORMAL,
            ).to_edge(DOWN, buff=0.22)

            # Transition previous frontier (GREEN -> RED) synchronously on both sides
            anims = []
            if prev_left_line is not None:
                anims.append(
                    prev_left_line.animate.set_stroke(
                        EXPANDED_COLOR, width=1.6, opacity=0.35
                    )
                )
            if prev_left_dots is not None:
                anims.append(
                    prev_left_dots.animate.set_color(EXPANDED_COLOR).set_opacity(0.78)
                )
            if prev_right_dots is not None:
                anims.append(
                    prev_right_dots.animate.set_color(EXPANDED_COLOR).set_opacity(0.72)
                )

            # Spawn new GREEN frontier on both sides
            if left_line is not None:
                anims.append(Create(left_line))
            anims.append(FadeIn(left_dots, scale=1.15))
            anims.append(FadeIn(right_dots, scale=1.20))

            if badge is None:
                anims.append(FadeIn(new_badge))
                anims.append(FadeIn(new_caption))
            else:
                anims.append(ReplacementTransform(badge, new_badge))
                anims.append(ReplacementTransform(caption, new_caption))

            if B == 2:
                anims.append(Create(diag_line))
                anims.append(FadeIn(diag_lbl))

            self.play(*anims, run_time=1.05 if B <= 2 else 1.25)

            if len(equator_flashes) > 0:
                self.play(
                    Create(left_flashes),
                    Create(equator_flashes),
                    run_time=0.45,
                )
                self.play(
                    FadeOut(left_flashes),
                    FadeOut(equator_flashes),
                    run_time=0.35,
                )

            if prev_left_dots is not None:
                all_expanded_left.add(prev_left_dots)
            if prev_right_dots is not None:
                all_expanded_right.add(prev_right_dots)

            prev_left_line = left_line
            prev_left_dots = left_dots
            prev_right_dots = right_dots
            badge, caption = new_badge, new_caption
            self.wait(1.2 if B <= 2 else 1.0)

        # --------------------------------------------------------
        # 5. Reveal Emergent Hyperbolic Foliation (xw = c, x/w = r)
        # --------------------------------------------------------
        # Equator hyperbola xw = 1 (Gold)
        eq_curve = right_axes.plot(
            lambda x: 1.0 / x,
            x_range=[1.0 / (VIEW_MAX - 0.15), VIEW_MAX - 0.15],
            color=GOLD_C,
            stroke_width=2.6,
            z_index=6,
        )
        eq_lbl = MathTex(r"E_0: xw = 1", font_size=20, color=GOLD_B).move_to(
            right_axes.c2p(3.25, 0.62)
        )

        # Off-equator hyperbolas xw = 1/2, 2, 3
        off_hyperbolas = VGroup()
        for c in [0.5, 2.0, 3.0]:
            xmin = max(0.15, c / (VIEW_MAX - 0.15))
            xmax = VIEW_MAX - 0.15
            if xmin < xmax:
                off_hyperbolas.add(
                    DashedVMobject(
                        right_axes.plot(
                            lambda x, c=c: c / x,
                            x_range=[xmin, xmax],
                            color=GOLD_E,
                            stroke_width=1.3,
                            stroke_opacity=0.60,
                        ),
                        num_dashes=28,
                    )
                )

        # Constant-ratio rays x/w = 1/2, 1, 2
        rays = VGroup()
        for slope in [0.5, 1.0, 2.0]:
            xmax = min(VIEW_MAX - 0.15, (VIEW_MAX - 0.15) / slope)
            rays.add(
                DashedLine(
                    right_axes.c2p(0.05, 0.05 * slope),
                    right_axes.c2p(xmax, xmax * slope),
                    color=TEAL_B,
                    stroke_width=1.6 if slope == 1.0 else 1.2,
                    stroke_opacity=0.75 if slope == 1.0 else 0.45,
                )
            )
        ray_lbl = MathTex(r"x/w = 1", font_size=19, color=TEAL_A).move_to(
            right_axes.c2p(3.65, 3.95)
        )

        final_cap = Text(
            "Constant-product hyperbolas (xw) & constant-ratio rays (x/w) — zero curvature postulated",
            font_size=15,
            color=GOLD_A,
            weight=BOLD,
        ).to_edge(DOWN, buff=0.22)

        self.play(
            Create(eq_curve),
            FadeIn(eq_lbl),
            FadeIn(off_hyperbolas),
            Create(rays),
            FadeIn(ray_lbl),
            ReplacementTransform(caption, final_cap),
            run_time=1.4,
        )
        self.wait(1.2)

        # --------------------------------------------------------
        # 6. Bonus Finale: Native J(x, w) = (w, x^{-1}) Sync Jump!
        #    (4, 2) on B=3 (L=2,1) -> J(4,2) = (2, 1/4) on B=3 (L=1,2)
        # --------------------------------------------------------
        p1_left = left_axes.c2p(2, 1)
        p2_left = left_axes.c2p(1, 2)
        p1_right = right_axes.c2p(4.0, 2.0)
        p2_right = right_axes.c2p(2.0, 0.25)

        j_arc_left = CurvedArrow(
            p1_left,
            p2_left,
            angle=0.55,
            color=J_JUMP_COLOR,
            stroke_width=3.2,
            z_index=15,
        )
        j_arc_right = CurvedArrow(
            p1_right,
            p2_right,
            angle=-0.45,
            color=J_JUMP_COLOR,
            stroke_width=3.2,
            z_index=15,
        )
        j_dot1_r = Dot(p1_right, radius=0.095, color=J_JUMP_COLOR, z_index=16)
        j_dot2_r = Dot(p2_right, radius=0.095, color=J_JUMP_COLOR, z_index=16)
        j_lbl = MathTex(
            r"J(4,\, 2) = (2,\, \tfrac{1}{4})",
            font_size=20,
            color=J_JUMP_COLOR,
        ).move_to(right_axes.c2p(3.15, 1.45))

        j_cap = Tex(
            r"\textbf{Symplectic $J(x,w) = (w, x^{-1})$ preserves budget $B = 3$ while rotating sectors across $\sigma = \tfrac{1}{2}$}",
            font_size=22,
            color=J_JUMP_COLOR,
        ).to_edge(DOWN, buff=0.22)

        self.play(
            FadeIn(j_dot1_r),
            Create(j_arc_left),
            Create(j_arc_right),
            FadeIn(j_dot2_r),
            FadeIn(j_lbl),
            ReplacementTransform(final_cap, j_cap),
            run_time=1.3,
        )
        self.wait(2.5)

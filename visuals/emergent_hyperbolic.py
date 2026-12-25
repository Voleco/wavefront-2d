from fractions import Fraction

from manim import *

# ============================================================
# Exact Prime-Generated Free Abelian Group (Primes {2, 3, 5})
# ============================================================

PRIMES = (2, 3, 5)


def prime_vec_to_frac(vec: tuple[int, ...]) -> Fraction:
    val = Fraction(1, 1)
    for p, e in zip(PRIMES, vec):
        if e > 0:
            val *= Fraction(p**e, 1)
        elif e < 0:
            val *= Fraction(1, p ** (-e))
    return val


def word_len(vec: tuple[int, ...]) -> int:
    return sum(abs(e) for e in vec)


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

        subtitle = Text(
            "Two Flat Prime Lattices  +  Shared Resource  L(x) + L(w) ≤ B   ⟹   Hyperbolic Foliation in ℚ²₊",
            font_size=15,
            color=GRAY_B,
        ).next_to(title, DOWN, buff=0.08)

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
        left_hdr = Text(
            "Shared-Budget Space  (Flat ℓ₁ Lattice)",
            font_size=16,
            color=BLUE_B,
            weight=BOLD,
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
            stroke_opacity=0.7,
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
        right_hdr = Text(
            "State Space  (x, w) ∈ ℚ²₊  (Primes {2, 3, 5})",
            font_size=16,
            color=TEAL_B,
            weight=BOLD,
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

        # Budget badge centered above the bridge
        def make_budget_badge(B: int) -> VGroup:
            bg = RoundedRectangle(
                width=2.15,
                height=0.52,
                corner_radius=0.12,
                fill_color="#161B22",
                fill_opacity=0.95,
                stroke_color=BLUE_C,
                stroke_width=2.0,
            )
            txt = MathTex(rf"B = {B}", font_size=28, color=WHITE).move_to(bg)
            return VGroup(bg, txt).move_to([-0.05, 1.35, 0])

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
            run_time=1.0,
        )

        # --------------------------------------------------------
        # 4. Layer-by-Layer Wavefront Growth: B = 0, 1, 2, 3, 4
        # --------------------------------------------------------
        layer_colors = [
            WHITE,  # B = 0
            BLUE_C,  # B = 1
            TEAL_C,  # B = 2
            PURPLE_B,  # B = 3
            BLUE_B,  # B = 4
        ]
        layer_notes = {
            0: "B = 0: Origin state (1, 1) — zero word length",
            1: "B = 1: Pure coordinate cross (x = 1 or w = 1) — still flat",
            2: "B = 2: Perfect Cancellation! Gold dots lock onto the hyperbola xw = 1",
            3: "B = 3: Asymmetric sectors populate off-equator hyperbolas xw = p/q",
            4: "B = 4: Dense hyperbolic foliation emerges natively from L(x) + L(w) = B",
        }

        all_left_layers = VGroup()
        all_right_layers = VGroup()
        badge = None
        caption = None

        for B in range(MAX_B + 1):
            col = layer_colors[B]
            states = gen_horizon_states(B)

            # --- Left layer: Horizon line Omega_B and sector dots ---
            left_layer = VGroup()
            if B > 0:
                h_line = Line(
                    left_axes.c2p(0, B),
                    left_axes.c2p(B, 0),
                    stroke_color=col,
                    stroke_width=2.6,
                )
                left_layer.add(h_line)

            for k in range(B + 1):
                is_mid = B > 0 and 2 * k == B
                dot = Dot(
                    left_axes.c2p(k, B - k),
                    radius=0.095 if is_mid else 0.068,
                    color=GOLD_C if is_mid else col,
                    z_index=6 if is_mid else 4,
                )
                left_layer.add(dot)

            # --- Right layer: Rational points (x, w) inside viewport ---
            right_layer = VGroup()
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
                        # Equator xw = 1 (Perfect Cancellation L(xw) = 0)
                        d = Dot(
                            pt,
                            radius=0.078 if B <= 2 else 0.062,
                            color=GOLD_C,
                            z_index=10,
                        )
                        right_layer.add(d)
                        if B == 2:
                            equator_flashes.add(
                                Circle(
                                    radius=0.16, color=GOLD_A, stroke_width=2.2
                                ).move_to(pt)
                            )
                    else:
                        r_dot = 0.055 if B <= 2 else (0.042 if B == 3 else 0.032)
                        d = Dot(
                            pt,
                            radius=r_dot,
                            color=col,
                            fill_opacity=0.88 if B <= 3 else 0.72,
                            z_index=5,
                        )
                        right_layer.add(d)

            new_badge = make_budget_badge(B)
            new_caption = Text(
                layer_notes[B],
                font_size=16,
                color=GOLD_A if B == 2 else GRAY_A,
                weight=BOLD if B == 2 else NORMAL,
            ).to_edge(DOWN, buff=0.22)

            # Dim previous layers slightly so the new wavefront pops
            dim_anims = []
            if len(all_left_layers) > 0:
                dim_anims.append(all_left_layers.animate.set_opacity(0.42))
            if len(all_right_layers) > 0:
                dim_anims.append(all_right_layers.animate.set_opacity(0.48))

            anims = dim_anims + [
                FadeIn(left_layer, scale=1.05),
                FadeIn(right_layer, scale=1.15),
            ]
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
                self.play(Create(equator_flashes), run_time=0.45)
                self.play(FadeOut(equator_flashes), run_time=0.35)

            all_left_layers.add(left_layer)
            all_right_layers.add(right_layer)
            badge, caption = new_badge, new_caption
            self.wait(1.2 if B <= 2 else 1.0)

        # --------------------------------------------------------
        # 5. Reveal Emergent Hyperbolic Foliation (xw = c, x/w = r)
        # --------------------------------------------------------
        # Restore full opacity of all accumulated dots
        self.play(
            all_left_layers.animate.set_opacity(0.85),
            all_right_layers.animate.set_opacity(0.90),
            run_time=0.5,
        )

        # Equator hyperbola xw = 1 (Gold)
        eq_curve = right_axes.plot(
            lambda x: 1.0 / x,
            x_range=[1.0 / (VIEW_MAX - 0.15), VIEW_MAX - 0.15],
            color=GOLD_C,
            stroke_width=2.6,
        )
        eq_lbl = MathTex(r"E_0: xw = 1", font_size=20, color=GOLD_B).move_to(
            right_axes.c2p(3.25, 0.62)
        )

        # Off-equator hyperbolas xw = 2, 1/2, 3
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
                            color=ORANGE,
                            stroke_width=1.3,
                            stroke_opacity=0.55,
                        ),
                        num_dashes=28,
                    )
                )

        # Constant-ratio rays x/w = 1, 2, 1/2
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
            color=GREEN_B,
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
        # --------------------------------------------------------
        # Take (x, w) = (3, 1/2) on B=2 -> L(x)=1, L(w)=1? Wait: L(3)=1, L(1/2)=1 (B=2)
        # Better asymmetric sector on B=3: (x, w) = (4, 1/2) -> L(4)=2, L(1/2)=1
        # J(4, 1/2) = (1/2, 1/4) -> L=1, L=2 (swaps sectors (2,1) <-> (1,2)!)
        # Or (x, w) = (3, 1/4)? L(3)=1, L(1/4)=2 -> J(3, 1/4) = (1/4, 1/3)
        # Even cleaner inside view: (x, w) = (4, 2) -> L=2, L=1 (B=3) -> J(4, 2) = (2, 1/4) -> L=1, L=2!
        p1_left = left_axes.c2p(2, 1)
        p2_left = left_axes.c2p(1, 2)
        p1_right = right_axes.c2p(4.0, 2.0)
        p2_right = right_axes.c2p(2.0, 0.25)

        j_arc_left = CurvedArrow(
            p1_left, p2_left, angle=0.55, color=RED_C, stroke_width=3.2, z_index=15
        )
        j_arc_right = CurvedArrow(
            p1_right, p2_right, angle=-0.45, color=RED_C, stroke_width=3.2, z_index=15
        )
        j_dot1_r = Dot(p1_right, radius=0.09, color=RED_B, z_index=16)
        j_dot2_r = Dot(p2_right, radius=0.09, color=RED_B, z_index=16)
        j_lbl = MathTex(
            r"J(4,\, 2) = (2,\, \tfrac{1}{4})",
            font_size=20,
            color=RED_B,
        ).move_to(right_axes.c2p(3.15, 1.45))

        j_cap = Text(
            "Symplectic J(x,w) = (w, x⁻¹) preserves budget B = 3 while rotating sectors across σ = 1/2",
            font_size=15,
            color=RED_B,
            weight=BOLD,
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

FROM python:3.12-slim

WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

COPY main.py payments_stripe.py ./

# SQLite fallback lives here when Supabase is not configured.
# Set SUPABASE_URL/SUPABASE_KEY for durable cloud persistence.
RUN mkdir -p /app/data
ENV RESCUENOW_DB_PATH=/app/data/rescuenow.db
ENV PORT=8080

EXPOSE 8080
CMD ["python", "main.py"]
